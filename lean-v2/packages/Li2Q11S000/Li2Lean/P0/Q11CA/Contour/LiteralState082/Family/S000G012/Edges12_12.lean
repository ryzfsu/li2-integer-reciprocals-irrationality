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
def q11EdgeS000G012082F03U : Rat := ((7383384906644934848181 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082F03LogArgument : Rat := ((54515125892153837721322559870370249519008761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082F03AtanArgument : Rat := ((7383384906644934848181 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082F03U_exact : q11EdgeS000G012082X + frequencyEdge 3 = q11EdgeS000G012082F03U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 2 + (7 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (7383384906644934848181 : Int) * 1250114904365912845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G012082X + frequencyEdge 3) = N3.frac (7383384906644934848181) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082F03U = N3.frac (7383384906644934848181) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7383384906644934848181 : Int) * 1250114904365912845000 = (7383384906644934848181 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X + frequencyEdge 3) = q11EdgeS000G012082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082F03LogArgument_exact : q11EdgeS000G012082F03U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082F03LogArgument := by
  have hBridge1 : q11EdgeS000G012082F03U = N3.frac (7383384906644934848181) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7383384906644934848181 : Int) * (7383384906644934848181 : Int) * (1562787274117795418332975970135994025000000 : Int) = (54514372679672233283241934870370249519008761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082F03U * q11EdgeS000G012082F03U) = N3.frac (54514372679672233283241934870370249519008761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03U ^ 2) = (q11EdgeS000G012082F03U * q11EdgeS000G012082F03U) := pow_two q11EdgeS000G012082F03U
  have hBridge8 : (q11EdgeS000G012082F03U ^ 2) = N3.frac (54514372679672233283241934870370249519008761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54514372679672233283241934870370249519008761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (54515125892153837721322559870370249519008761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082F03U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (54515125892153837721322559870370249519008761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082F03LogArgument = N3.frac (54515125892153837721322559870370249519008761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54515125892153837721322559870370249519008761 : Int) * 1562787274117795418332975970135994025000000 = (54515125892153837721322559870370249519008761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082F03U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082F03AtanArgument_exact : q11EdgeS000G012082F03U / q11EdgeS000G012082Y = q11EdgeS000G012082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G012082F03U = N3.frac (7383384906644934848181) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7383384906644934848181 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (7383384906644934848181 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082F03U / q11EdgeS000G012082Y) = N3.frac (7383384906644934848181) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082F03AtanArgument = N3.frac (7383384906644934848181) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7383384906644934848181 : Int) * 27444716825000000000 = (7383384906644934848181 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082F03U / q11EdgeS000G012082Y) = q11EdgeS000G012082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082F03LogK : Int := 5
def q11EdgeS000G012082F03LogDown : Rat := ((599289965363 : Rat) / 549755813888)
def q11EdgeS000G012082F03LogUp : Rat := ((1198579930727 : Rat) / 1099511627776)
def q11EdgeS000G012082F03LogY : Rat := ((49534151475 : Rat) / 1149045779251)
theorem q11EdgeS000G012082F03LogK_exact : logRed q11EdgeS000G012082F03LogArgument = q11EdgeS000G012082F03LogK := by
  have hBridge1 : q11EdgeS000G012082F03LogArgument = N3.frac (54515125892153837721322559870370249519008761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (586336056291710698527011836635599123512841 : Int) * 54515125892153837721322559870370249519008761 + (-20453317257715461116816601733104567125180503 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082F03LogArgument.num = (54515125892153837721322559870370249519008761 : Int) ∧ q11EdgeS000G012082F03LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (586336056291710698527011836635599123512841) (-20453317257715461116816601733104567125180503) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54515125892153837721322559870370249519008761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54515125892153837721322559870370249519008761 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54515125892153837721322559870370249519008761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50009192771769453386655231044351808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54515125892153837721322559870370249519008761 : Int) * 1 * (50009192771769453386655231044351808800000000 : Int) = (54515125892153837721322559870370249519008761 : Int) * 1562787274117795418332975970135994025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082F03LogArgument / pow2z (5 : Int)) = N3.frac (54515125892153837721322559870370249519008761) (50009192771769453386655231044351808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50009192771769453386655231044351808800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50009192771769453386655231044351808799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54515125892153837721322559870370249519008761 : Int) * 3 ≤ (4 : Int) * 50009192771769453386655231044351808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36491393410616300382653244566296486642973717 rfl
  have hBridge42 : (q11EdgeS000G012082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50009192771769453386655231044351808800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50009192771769453386655231044351808799999999 rfl
  have hInt45 : (2 : Int) * 50009192771769453386655231044351808800000000 ≤ (54515125892153837721322559870370249519008761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63526992132922606390657217522407130957026283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G012082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54515125892153837721322559870370249519008761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G012082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G012082F03LogDown_exact : rdn (q11EdgeS000G012082F03LogArgument / pow2z q11EdgeS000G012082F03LogK) = q11EdgeS000G012082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogArgument = N3.frac (54515125892153837721322559870370249519008761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50009192771769453386655231044351808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54515125892153837721322559870370249519008761 : Int) * 1 * (50009192771769453386655231044351808800000000 : Int) = (54515125892153837721322559870370249519008761 : Int) * 1562787274117795418332975970135994025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F03LogArgument / pow2z q11EdgeS000G012082F03LogK) = N3.frac (54515125892153837721322559870370249519008761) (50009192771769453386655231044351808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50009192771769453386655231044351808800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198579930726 : Int) * 50009192771769453386655231044351808800000000 ≤ (54515125892153837721322559870370249519008761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45018970956605548637292975371806672314945536 rfl
  have hInt18 : (54515125892153837721322559870370249519008761 : Int) * 1099511627776 < ((1198579930726 : Int)+1) * 50009192771769453386655231044351808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4990221815163904749362255672545136485054463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082F03LogArgument / pow2z q11EdgeS000G012082F03LogK)) = N3.frac (1198579930726) 1099511627776 := root129_rdn_cert (1198579930726 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F03LogDown = N3.frac (599289965363) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198579930726 : Int) * 549755813888 = (599289965363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082F03LogArgument / pow2z q11EdgeS000G012082F03LogK)) = q11EdgeS000G012082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F03LogUp_exact : rup (q11EdgeS000G012082F03LogArgument / pow2z q11EdgeS000G012082F03LogK) = q11EdgeS000G012082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogArgument = N3.frac (54515125892153837721322559870370249519008761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50009192771769453386655231044351808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54515125892153837721322559870370249519008761 : Int) * 1 * (50009192771769453386655231044351808800000000 : Int) = (54515125892153837721322559870370249519008761 : Int) * 1562787274117795418332975970135994025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F03LogArgument / pow2z q11EdgeS000G012082F03LogK) = N3.frac (54515125892153837721322559870370249519008761) (50009192771769453386655231044351808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50009192771769453386655231044351808800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198579930727 : Int)-1) * 50009192771769453386655231044351808800000000 < (54515125892153837721322559870370249519008761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45018970956605548637292975371806672314945535 rfl
  have hInt18 : (54515125892153837721322559870370249519008761 : Int) * 1099511627776 ≤ (1198579930727 : Int) * 50009192771769453386655231044351808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4990221815163904749362255672545136485054464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082F03LogArgument / pow2z q11EdgeS000G012082F03LogK)) = N3.frac (1198579930727) 1099511627776 := root129_rup_cert (1198579930727 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F03LogUp = N3.frac (1198579930727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198579930727 : Int) * 1099511627776 = (1198579930727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082F03LogArgument / pow2z q11EdgeS000G012082F03LogK)) = q11EdgeS000G012082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F03LogY_exact : logCoordinate q11EdgeS000G012082F03LogDown = q11EdgeS000G012082F03LogY := by
  have hBridge1 : q11EdgeS000G012082F03LogDown = N3.frac (599289965363) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599289965363 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49534151475 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082F03LogDown - (1 : Rat)) = N3.frac (49534151475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599289965363 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1149045779251 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082F03LogDown + (1 : Rat)) = N3.frac (1149045779251) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49534151475 : Int) * 549755813888 * (1149045779251 : Int) = (49534151475 : Int) * 549755813888 * (1149045779251 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082F03LogDown - (1 : Rat)) / (q11EdgeS000G012082F03LogDown + (1 : Rat))) = N3.frac (49534151475) (1149045779251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082F03LogDown = ((q11EdgeS000G012082F03LogDown - (1 : Rat)) / (q11EdgeS000G012082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082F03LogDown = N3.frac (49534151475) (1149045779251) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt23 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49534151475 : Int) * 1149045779251 = (49534151475 : Int) * 1149045779251 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082F03LogDown = q11EdgeS000G012082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082F03LogH0 : Rat := ((309124401363477095025912852626882393150586512603248241298243824538797254567133521044059509179541712068819119007451108259452 : Rat) / 308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077)
def q11EdgeS000G012082F03LogH1 : Rat := ((234246981695281155003109673220441806671218087398664988660550817764327215062280400404307144160360077 : Rat) / 701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231)
def q11EdgeS000G012082F03LogH2 : Rat := ((177456395632535642977518120944004130145343235916421190447830149329030297952 : Rat) / 886104047548377237613265706409526507393924258383781670046521316299904755385)
def q11EdgeS000G012082F03LogH3 : Rat := ((19203051417024802824240096245387680530242020329511 : Rat) / 134227052127671848058816617373476114883099963634077)
def q11EdgeS000G012082F03LogH4 : Rat := ((14545450920421050245411636 : Rat) / 130710314078639244389979099)
def q11EdgeS000G012082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F03LogP1 : Rat := ((2453632162348244675625 : Rat) / 1320306202814537822121001)
def q11EdgeS000G012082F03LogP2 : Rat := ((6020310788109722916838789256601161469140625 : Rat) / 1743208469190543481283332693162027466014285242001)
def q11EdgeS000G012082F03LogP3 : Rat := ((14771628177038124511231063253219833602321414366600375400634765625 : Rat) / 2301568954671109708086404432232536382841361710087744597523431990389363001)
def q11EdgeS000G012082F03LogP4 : Rat := ((36244141985430313063882818755228557074985538340876435877359058718229314624176025390625 : Rat) / 3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001)
def q11EdgeS000G012082F03LogP5 : Rat := ((88929792472168181012294267546019665420462397689373679937703389183410959738080334593428362026309967041015625 : Rat) / 4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001)
def q11EdgeS000G012082F03LogP6 : Rat := ((218200999000666665537671707296219367498736375026501703652288878796138134650281088403214743991413551503523292832434177398681640625 : Rat) / 5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001)
theorem q11EdgeS000G012082F03LogH6_exact : hsum (q11EdgeS000G012082F03LogY ^ 2) 6 0 = q11EdgeS000G012082F03LogH6 := by
  have hBridge1 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt2 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge6 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge8 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082F03LogH5_exact : hsum (q11EdgeS000G012082F03LogY ^ 2) 5 1 = q11EdgeS000G012082F03LogH5 := by
  have hBridge1 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt2 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge6 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge8 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2453632162348244675625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320306202814537822121001 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH6)) = q11EdgeS000G012082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 5 0 q11EdgeS000G012082F03LogH6 q11EdgeS000G012082F03LogH5 q11EdgeS000G012082F03LogH6_exact hBridge32
theorem q11EdgeS000G012082F03LogH4_exact : hsum (q11EdgeS000G012082F03LogY ^ 2) 4 2 = q11EdgeS000G012082F03LogH4 := by
  have hBridge1 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt2 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge6 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge8 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogH4 = N3.frac (14545450920421050245411636) (130710314078639244389979099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14523368230959916043331011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2453632162348244675625 : Int) * (1 : Int) * (14523368230959916043331011 : Int) = (2453632162348244675625 : Int) * 1320306202814537822121001 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH5) = N3.frac (2453632162348244675625) (14523368230959916043331011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14523368230959916043331011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130710314078639244389979099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14523368230959916043331011 + (2453632162348244675625 : Int) * 9) * (130710314078639244389979099 : Int) = (14545450920421050245411636 : Int) * 9 * 14523368230959916043331011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH5)) = N3.frac (14545450920421050245411636) (130710314078639244389979099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130710314078639244389979099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130710314078639244389979099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14545450920421050245411636 : Int) * 130710314078639244389979099 = (14545450920421050245411636 : Int) * 130710314078639244389979099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH5)) = q11EdgeS000G012082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 4 1 q11EdgeS000G012082F03LogH5 q11EdgeS000G012082F03LogH4 q11EdgeS000G012082F03LogH5_exact hBridge32
theorem q11EdgeS000G012082F03LogH3_exact : hsum (q11EdgeS000G012082F03LogY ^ 2) 3 3 = q11EdgeS000G012082F03LogH3 := by
  have hBridge1 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt2 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge6 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge8 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogH3 = N3.frac (19203051417024802824240096245387680530242020329511) (134227052127671848058816617373476114883099963634077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F03LogH4 = N3.frac (14545450920421050245411636) (130710314078639244389979099) := rfl
  have hInt19 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130710314078639244389979099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19175293161095978294116659624782302126157137662011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2453632162348244675625 : Int) * (14545450920421050245411636 : Int) * (19175293161095978294116659624782302126157137662011 : Int) = (3965465132689218589062374372196914869268952500 : Int) * 1320306202814537822121001 * 130710314078639244389979099 := rfl
  have hBridge23 : ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH4) = N3.frac (3965465132689218589062374372196914869268952500) (19175293161095978294116659624782302126157137662011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19175293161095978294116659624782302126157137662011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134227052127671848058816617373476114883099963634077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19175293161095978294116659624782302126157137662011 + (3965465132689218589062374372196914869268952500 : Int) * 7) * (134227052127671848058816617373476114883099963634077 : Int) = (19203051417024802824240096245387680530242020329511 : Int) * 7 * 19175293161095978294116659624782302126157137662011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH4)) = N3.frac (19203051417024802824240096245387680530242020329511) (134227052127671848058816617373476114883099963634077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134227052127671848058816617373476114883099963634077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134227052127671848058816617373476114883099963634077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19203051417024802824240096245387680530242020329511 : Int) * 134227052127671848058816617373476114883099963634077 = (19203051417024802824240096245387680530242020329511 : Int) * 134227052127671848058816617373476114883099963634077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH4)) = q11EdgeS000G012082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 3 2 q11EdgeS000G012082F03LogH4 q11EdgeS000G012082F03LogH3 q11EdgeS000G012082F03LogH4_exact hBridge32
theorem q11EdgeS000G012082F03LogH2_exact : hsum (q11EdgeS000G012082F03LogY ^ 2) 2 4 = q11EdgeS000G012082F03LogH2 := by
  have hBridge1 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt2 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge6 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge8 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogH2 = N3.frac (177456395632535642977518120944004130145343235916421190447830149329030297952) (886104047548377237613265706409526507393924258383781670046521316299904755385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F03LogH3 = N3.frac (19203051417024802824240096245387680530242020329511) (134227052127671848058816617373476114883099963634077) := rfl
  have hInt19 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134227052127671848058816617373476114883099963634077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177220809509675447522653141281905301478784851676756334009304263259980951077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2453632162348244675625 : Int) * (19203051417024802824240096245387680530242020329511 : Int) * (177220809509675447522653141281905301478784851676756334009304263259980951077 : Int) = (47117224572039090972995932419765733311676847932971287705177213809869375 : Int) * 1320306202814537822121001 * 134227052127671848058816617373476114883099963634077 := rfl
  have hBridge23 : ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH3) = N3.frac (47117224572039090972995932419765733311676847932971287705177213809869375) (177220809509675447522653141281905301478784851676756334009304263259980951077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177220809509675447522653141281905301478784851676756334009304263259980951077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (886104047548377237613265706409526507393924258383781670046521316299904755385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177220809509675447522653141281905301478784851676756334009304263259980951077 + (47117224572039090972995932419765733311676847932971287705177213809869375 : Int) * 5) * (886104047548377237613265706409526507393924258383781670046521316299904755385 : Int) = (177456395632535642977518120944004130145343235916421190447830149329030297952 : Int) * 5 * 177220809509675447522653141281905301478784851676756334009304263259980951077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH3)) = N3.frac (177456395632535642977518120944004130145343235916421190447830149329030297952) (886104047548377237613265706409526507393924258383781670046521316299904755385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (886104047548377237613265706409526507393924258383781670046521316299904755385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (886104047548377237613265706409526507393924258383781670046521316299904755385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177456395632535642977518120944004130145343235916421190447830149329030297952 : Int) * 886104047548377237613265706409526507393924258383781670046521316299904755385 = (177456395632535642977518120944004130145343235916421190447830149329030297952 : Int) * 886104047548377237613265706409526507393924258383781670046521316299904755385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH3)) = q11EdgeS000G012082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 2 3 q11EdgeS000G012082F03LogH3 q11EdgeS000G012082F03LogH2 q11EdgeS000G012082F03LogH3_exact hBridge32
theorem q11EdgeS000G012082F03LogH1_exact : hsum (q11EdgeS000G012082F03LogY ^ 2) 1 5 = q11EdgeS000G012082F03LogH1 := by
  have hBridge1 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt2 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge6 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge8 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogH1 = N3.frac (234246981695281155003109673220441806671218087398664988660550817764327215062280400404307144160360077) (701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F03LogH2 = N3.frac (177456395632535642977518120944004130145343235916421190447830149329030297952) (886104047548377237613265706409526507393924258383781670046521316299904755385) := rfl
  have hInt19 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (886104047548377237613265706409526507393924258383781670046521316299904755385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233985734063438124583816300052739224106029396117506102710880542653576003611381008364469089355268077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2453632162348244675625 : Int) * (177456395632535642977518120944004130145343235916421190447830149329030297952 : Int) * (233985734063438124583816300052739224106029396117506102710880542653576003611381008364469089355268077 : Int) = (87082543947676806431124389234194188396230427052961983223425036917070483633130679946018268364000 : Int) * 1320306202814537822121001 * 886104047548377237613265706409526507393924258383781670046521316299904755385 := rfl
  have hBridge23 : ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH2) = N3.frac (87082543947676806431124389234194188396230427052961983223425036917070483633130679946018268364000) (233985734063438124583816300052739224106029396117506102710880542653576003611381008364469089355268077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233985734063438124583816300052739224106029396117506102710880542653576003611381008364469089355268077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233985734063438124583816300052739224106029396117506102710880542653576003611381008364469089355268077 + (87082543947676806431124389234194188396230427052961983223425036917070483633130679946018268364000 : Int) * 3) * (701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231 : Int) = (234246981695281155003109673220441806671218087398664988660550817764327215062280400404307144160360077 : Int) * 3 * 233985734063438124583816300052739224106029396117506102710880542653576003611381008364469089355268077 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH2)) = N3.frac (234246981695281155003109673220441806671218087398664988660550817764327215062280400404307144160360077) (701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234246981695281155003109673220441806671218087398664988660550817764327215062280400404307144160360077 : Int) * 701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231 = (234246981695281155003109673220441806671218087398664988660550817764327215062280400404307144160360077 : Int) * 701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH2)) = q11EdgeS000G012082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 1 4 q11EdgeS000G012082F03LogH2 q11EdgeS000G012082F03LogH1 q11EdgeS000G012082F03LogH2_exact hBridge32
theorem q11EdgeS000G012082F03LogH0_exact : hsum (q11EdgeS000G012082F03LogY ^ 2) 0 6 = q11EdgeS000G012082F03LogH0 := by
  have hBridge1 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt2 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge6 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge8 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F03LogH0 = N3.frac (309124401363477095025912852626882393150586512603248241298243824538797254567133521044059509179541712068819119007451108259452) (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F03LogH1 = N3.frac (234246981695281155003109673220441806671218087398664988660550817764327215062280400404307144160360077) (701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231) := rfl
  have hInt19 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2453632162348244675625 : Int) * (234246981695281155003109673220441806671218087398664988660550817764327215062280400404307144160360077 : Int) * (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 : Int) = (191585309406847463234915200881406468904946455013632878636891258712030671311622880733323088149941010232997060666021674375 : Int) * 1320306202814537822121001 * 701957202190314373751448900158217672318088188352518308132641627960728010834143025093407268065804231 := rfl
  have hBridge23 : ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH1) = N3.frac (191585309406847463234915200881406468904946455013632878636891258712030671311622880733323088149941010232997060666021674375) (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 + (191585309406847463234915200881406468904946455013632878636891258712030671311622880733323088149941010232997060666021674375 : Int) * 1) * (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 : Int) = (309124401363477095025912852626882393150586512603248241298243824538797254567133521044059509179541712068819119007451108259452 : Int) * 1 * 308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH1)) = N3.frac (309124401363477095025912852626882393150586512603248241298243824538797254567133521044059509179541712068819119007451108259452) (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309124401363477095025912852626882393150586512603248241298243824538797254567133521044059509179541712068819119007451108259452 : Int) * 308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 = (309124401363477095025912852626882393150586512603248241298243824538797254567133521044059509179541712068819119007451108259452 : Int) * 308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F03LogY ^ 2) * q11EdgeS000G012082F03LogH1)) = q11EdgeS000G012082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 0 5 q11EdgeS000G012082F03LogH1 q11EdgeS000G012082F03LogH0 q11EdgeS000G012082F03LogH1_exact hBridge32
theorem q11EdgeS000G012082F03LogP0_exact : (q11EdgeS000G012082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F03LogP0 := by
  have hBridge1 : q11EdgeS000G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082F03LogP1_exact : (q11EdgeS000G012082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F03LogP1 := by
  have hBridge1 : q11EdgeS000G012082F03LogP1 = N3.frac (2453632162348244675625) (1320306202814537822121001) := rfl
  have hBridge2 : q11EdgeS000G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt4 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge8 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge10 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2453632162348244675625 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1 * 1320306202814537822121001 := rfl
  have hBridge15 : (q11EdgeS000G012082F03LogP0 * (q11EdgeS000G012082F03LogY ^ 2)) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2453632162348244675625 : Int) * 1320306202814537822121001 = (2453632162348244675625 : Int) * 1320306202814537822121001 := rfl
  have hBridge19 : (q11EdgeS000G012082F03LogP0 * (q11EdgeS000G012082F03LogY ^ 2)) = q11EdgeS000G012082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 0 q11EdgeS000G012082F03LogP0 q11EdgeS000G012082F03LogP1 q11EdgeS000G012082F03LogP0_exact hBridge19
theorem q11EdgeS000G012082F03LogP2_exact : (q11EdgeS000G012082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F03LogP2 := by
  have hBridge1 : q11EdgeS000G012082F03LogP2 = N3.frac (6020310788109722916838789256601161469140625) (1743208469190543481283332693162027466014285242001) := rfl
  have hBridge2 : q11EdgeS000G012082F03LogP1 = N3.frac (2453632162348244675625) (1320306202814537822121001) := rfl
  have hBridge3 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt4 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge8 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge10 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge9.trans hBridge8
  have hInt11 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1743208469190543481283332693162027466014285242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2453632162348244675625 : Int) * (2453632162348244675625 : Int) * (1743208469190543481283332693162027466014285242001 : Int) = (6020310788109722916838789256601161469140625 : Int) * 1320306202814537822121001 * 1320306202814537822121001 := rfl
  have hBridge15 : (q11EdgeS000G012082F03LogP1 * (q11EdgeS000G012082F03LogY ^ 2)) = N3.frac (6020310788109722916838789256601161469140625) (1743208469190543481283332693162027466014285242001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1743208469190543481283332693162027466014285242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1743208469190543481283332693162027466014285242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6020310788109722916838789256601161469140625 : Int) * 1743208469190543481283332693162027466014285242001 = (6020310788109722916838789256601161469140625 : Int) * 1743208469190543481283332693162027466014285242001 := rfl
  have hBridge19 : (q11EdgeS000G012082F03LogP1 * (q11EdgeS000G012082F03LogY ^ 2)) = q11EdgeS000G012082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 1 q11EdgeS000G012082F03LogP1 q11EdgeS000G012082F03LogP2 q11EdgeS000G012082F03LogP1_exact hBridge19
theorem q11EdgeS000G012082F03LogP3_exact : (q11EdgeS000G012082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F03LogP3 := by
  have hBridge1 : q11EdgeS000G012082F03LogP3 = N3.frac (14771628177038124511231063253219833602321414366600375400634765625) (2301568954671109708086404432232536382841361710087744597523431990389363001) := rfl
  have hBridge2 : q11EdgeS000G012082F03LogP2 = N3.frac (6020310788109722916838789256601161469140625) (1743208469190543481283332693162027466014285242001) := rfl
  have hBridge3 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt4 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge8 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge10 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge9.trans hBridge8
  have hInt11 : (1743208469190543481283332693162027466014285242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2301568954671109708086404432232536382841361710087744597523431990389363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6020310788109722916838789256601161469140625 : Int) * (2453632162348244675625 : Int) * (2301568954671109708086404432232536382841361710087744597523431990389363001 : Int) = (14771628177038124511231063253219833602321414366600375400634765625 : Int) * 1743208469190543481283332693162027466014285242001 * 1320306202814537822121001 := rfl
  have hBridge15 : (q11EdgeS000G012082F03LogP2 * (q11EdgeS000G012082F03LogY ^ 2)) = N3.frac (14771628177038124511231063253219833602321414366600375400634765625) (2301568954671109708086404432232536382841361710087744597523431990389363001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2301568954671109708086404432232536382841361710087744597523431990389363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2301568954671109708086404432232536382841361710087744597523431990389363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14771628177038124511231063253219833602321414366600375400634765625 : Int) * 2301568954671109708086404432232536382841361710087744597523431990389363001 = (14771628177038124511231063253219833602321414366600375400634765625 : Int) * 2301568954671109708086404432232536382841361710087744597523431990389363001 := rfl
  have hBridge19 : (q11EdgeS000G012082F03LogP2 * (q11EdgeS000G012082F03LogY ^ 2)) = q11EdgeS000G012082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 2 q11EdgeS000G012082F03LogP2 q11EdgeS000G012082F03LogP3 q11EdgeS000G012082F03LogP2_exact hBridge19
theorem q11EdgeS000G012082F03LogP4_exact : (q11EdgeS000G012082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F03LogP4 := by
  have hBridge1 : q11EdgeS000G012082F03LogP4 = N3.frac (36244141985430313063882818755228557074985538340876435877359058718229314624176025390625) (3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001) := rfl
  have hBridge2 : q11EdgeS000G012082F03LogP3 = N3.frac (14771628177038124511231063253219833602321414366600375400634765625) (2301568954671109708086404432232536382841361710087744597523431990389363001) := rfl
  have hBridge3 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt4 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge8 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge10 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge9.trans hBridge8
  have hInt11 : (2301568954671109708086404432232536382841361710087744597523431990389363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14771628177038124511231063253219833602321414366600375400634765625 : Int) * (2453632162348244675625 : Int) * (3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001 : Int) = (36244141985430313063882818755228557074985538340876435877359058718229314624176025390625 : Int) * 2301568954671109708086404432232536382841361710087744597523431990389363001 * 1320306202814537822121001 := rfl
  have hBridge15 : (q11EdgeS000G012082F03LogP3 * (q11EdgeS000G012082F03LogY ^ 2)) = N3.frac (36244141985430313063882818755228557074985538340876435877359058718229314624176025390625) (3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36244141985430313063882818755228557074985538340876435877359058718229314624176025390625 : Int) * 3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001 = (36244141985430313063882818755228557074985538340876435877359058718229314624176025390625 : Int) * 3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001 := rfl
  have hBridge19 : (q11EdgeS000G012082F03LogP3 * (q11EdgeS000G012082F03LogY ^ 2)) = q11EdgeS000G012082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 3 q11EdgeS000G012082F03LogP3 q11EdgeS000G012082F03LogP4 q11EdgeS000G012082F03LogP3_exact hBridge19
theorem q11EdgeS000G012082F03LogP5_exact : (q11EdgeS000G012082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F03LogP5 := by
  have hBridge1 : q11EdgeS000G012082F03LogP5 = N3.frac (88929792472168181012294267546019665420462397689373679937703389183410959738080334593428362026309967041015625) (4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001) := rfl
  have hBridge2 : q11EdgeS000G012082F03LogP4 = N3.frac (36244141985430313063882818755228557074985538340876435877359058718229314624176025390625) (3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001) := rfl
  have hBridge3 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt4 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge8 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge10 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge9.trans hBridge8
  have hInt11 : (3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36244141985430313063882818755228557074985538340876435877359058718229314624176025390625 : Int) * (2453632162348244675625 : Int) * (4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001 : Int) = (88929792472168181012294267546019665420462397689373679937703389183410959738080334593428362026309967041015625 : Int) * 3038775767057637981608003896788821092286096053474105230011435618877610436511441667071027134484001 * 1320306202814537822121001 := rfl
  have hBridge15 : (q11EdgeS000G012082F03LogP4 * (q11EdgeS000G012082F03LogY ^ 2)) = N3.frac (88929792472168181012294267546019665420462397689373679937703389183410959738080334593428362026309967041015625) (4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88929792472168181012294267546019665420462397689373679937703389183410959738080334593428362026309967041015625 : Int) * 4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001 = (88929792472168181012294267546019665420462397689373679937703389183410959738080334593428362026309967041015625 : Int) * 4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001 := rfl
  have hBridge19 : (q11EdgeS000G012082F03LogP4 * (q11EdgeS000G012082F03LogY ^ 2)) = q11EdgeS000G012082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 4 q11EdgeS000G012082F03LogP4 q11EdgeS000G012082F03LogP5 q11EdgeS000G012082F03LogP4_exact hBridge19
theorem q11EdgeS000G012082F03LogP6_exact : (q11EdgeS000G012082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F03LogP6 := by
  have hBridge1 : q11EdgeS000G012082F03LogP6 = N3.frac (218200999000666665537671707296219367498736375026501703652288878796138134650281088403214743991413551503523292832434177398681640625) (5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001) := rfl
  have hBridge2 : q11EdgeS000G012082F03LogP5 = N3.frac (88929792472168181012294267546019665420462397689373679937703389183410959738080334593428362026309967041015625) (4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001) := rfl
  have hBridge3 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hInt4 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge8 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge10 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge9.trans hBridge8
  have hInt11 : (4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88929792472168181012294267546019665420462397689373679937703389183410959738080334593428362026309967041015625 : Int) * (2453632162348244675625 : Int) * (5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001 : Int) = (218200999000666665537671707296219367498736375026501703652288878796138134650281088403214743991413551503523292832434177398681640625 : Int) * 4012114494208704513801012174363649177684176183743306602852038094546561349296388287835405014173919104656962622685520605001 * 1320306202814537822121001 := rfl
  have hBridge15 : (q11EdgeS000G012082F03LogP5 * (q11EdgeS000G012082F03LogY ^ 2)) = N3.frac (218200999000666665537671707296219367498736375026501703652288878796138134650281088403214743991413551503523292832434177398681640625) (5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218200999000666665537671707296219367498736375026501703652288878796138134650281088403214743991413551503523292832434177398681640625 : Int) * 5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001 = (218200999000666665537671707296219367498736375026501703652288878796138134650281088403214743991413551503523292832434177398681640625 : Int) * 5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001 := rfl
  have hBridge19 : (q11EdgeS000G012082F03LogP5 * (q11EdgeS000G012082F03LogY ^ 2)) = q11EdgeS000G012082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03LogY ^ 2) 5 q11EdgeS000G012082F03LogP5 q11EdgeS000G012082F03LogP6 q11EdgeS000G012082F03LogP5_exact hBridge19
def q11EdgeS000G012082F03LogPositive : QI := ⟨((3905473285747 : Rat) / 1099511627776), ((976368321437 : Rat) / 274877906944)⟩
theorem q11EdgeS000G012082F03LogPositive_exact : logPos q11EdgeS000G012082F03LogArgument q11EdgeS000G012082F03LogK = q11EdgeS000G012082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082F03LogArgument q11EdgeS000G012082F03LogK q11EdgeS000G012082F03LogDown q11EdgeS000G012082F03LogUp q11EdgeS000G012082F03LogY q11EdgeS000G012082F03LogH0 q11EdgeS000G012082F03LogP6 q11EdgeS000G012082F03LogPositive
    q11EdgeS000G012082F03LogDown_exact q11EdgeS000G012082F03LogUp_exact q11EdgeS000G012082F03LogY_exact q11EdgeS000G012082F03LogH0_exact q11EdgeS000G012082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F03LogDown = N3.frac (599289965363) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G012082F03LogUp = N3.frac (1198579930727) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082F03LogY = N3.frac (49534151475) (1149045779251) := rfl
  have hBridge7 : q11EdgeS000G012082F03LogH0 = N3.frac (309124401363477095025912852626882393150586512603248241298243824538797254567133521044059509179541712068819119007451108259452) (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077) := rfl
  have hBridge8 : q11EdgeS000G012082F03LogP6 = N3.frac (218200999000666665537671707296219367498736375026501703652288878796138134650281088403214743991413551503523292832434177398681640625) (5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599289965363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599289965362 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1149045779251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149045779250 rfl
  have hInt15 : (0 : Int) * 1149045779251 ≤ (49534151475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49534151475 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G012082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49534151475 : Int) * (309124401363477095025912852626882393150586512603248241298243824538797254567133521044059509179541712068819119007451108259452 : Int) * (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 : Int) = (15312214921757170957706536292169344119331654800381294961494560256188105222042527387946543876613572136697721865291134850180318968491700 : Int) * 1149045779251 * 308932816054070247562677937426000986681681566148234608419606933280085223895821898163326186091391771058586121946785086585077 := rfl
  have hBridge21 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0) = N3.frac (15312214921757170957706536292169344119331654800381294961494560256188105222042527387946543876613572136697721865291134850180318968491700) (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15312214921757170957706536292169344119331654800381294961494560256188105222042527387946543876613572136697721865291134850180318968491700 : Int) * (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 : Int) = (30624429843514341915413072584338688238663309600762589922989120512376210444085054775893087753227144273395443730582269700360637936983400 : Int) * 1 * 354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) = N3.frac (30624429843514341915413072584338688238663309600762589922989120512376210444085054775893087753227144273395443730582269700360637936983400) (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6086747884166740153948595748647135232366105755593171598794311765409361209466834836775155677309750108557239528336029732107551841126281361156540092661079005251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49534151475 : Int) * (218200999000666665537671707296219367498736375026501703652288878796138134650281088403214743991413551503523292832434177398681640625 : Int) * (6086747884166740153948595748647135232366105755593171598794311765409361209466834836775155677309750108557239528336029732107551841126281361156540092661079005251 : Int) = (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875 : Int) * 1149045779251 * 5297219653105864654169730621716624265424705123930115070452604554344529267294195413152736213661695474474349872045409527781881395043207526547726001 := rfl
  have hBridge31 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) = N3.frac (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875) (6086747884166740153948595748647135232366105755593171598794311765409361209466834836775155677309750108557239528336029732107551841126281361156540092661079005251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1149045779251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49534151475 : Int) * (49534151475 : Int) * (1320306202814537822121001 : Int) = (2453632162348244675625 : Int) * 1149045779251 * 1149045779251 := rfl
  have hBridge36 : (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) = N3.frac (2453632162348244675625) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G012082F03LogY ^ 2) = (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogY) := pow_two q11EdgeS000G012082F03LogY
  have hBridge38 : (q11EdgeS000G012082F03LogY ^ 2) = N3.frac (2453632162348244675625) (1320306202814537822121001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320306202814537822121001 - (2453632162348244675625 : Int) * 1) * (1320306202814537822121001 : Int) = (1317852570652189577445376 : Int) * 1 * 1320306202814537822121001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2)) = N3.frac (1317852570652189577445376) (1320306202814537822121001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6086747884166740153948595748647135232366105755593171598794311765409361209466834836775155677309750108557239528336029732107551841126281361156540092661079005251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320306202814537822121001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6075436386621049613309020622006281614292012679495786105143302090648019366733473524514738829272334752952389716284050775092164421651536582697381700644819173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317852570652189577445376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875 : Int) * 1320306202814537822121001 * (6075436386621049613309020622006281614292012679495786105143302090648019366733473524514738829272334752952389716284050775092164421651536582697381700644819173376 : Int) = (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875 : Int) * 6086747884166740153948595748647135232366105755593171598794311765409361209466834836775155677309750108557239528336029732107551841126281361156540092661079005251 * (1317852570652189577445376 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))) = N3.frac (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875) (6075436386621049613309020622006281614292012679495786105143302090648019366733473524514738829272334752952389716284050775092164421651536582697381700644819173376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6075436386621049613309020622006281614292012679495786105143302090648019366733473524514738829272334752952389716284050775092164421651536582697381700644819173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875 : Int) * (3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688 : Int) = (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875 : Int) * 1 * 6075436386621049613309020622006281614292012679495786105143302090648019366733473524514738829272334752952389716284050775092164421651536582697381700644819173376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2)))) = N3.frac (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875) (3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G012082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G012082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G012082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G012082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198579930727 : Int) * 549755813888 - (599289965363 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G012082F03LogUp - q11EdgeS000G012082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198579930726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599289965363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198579930726 : Int) = (1 : Int) * 1099511627776 * (599289965363 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G012082F03LogUp - q11EdgeS000G012082F03LogDown) / q11EdgeS000G012082F03LogDown) = N3.frac (1) (1198579930726) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30624429843514341915413072584338688238663309600762589922989120512376210444085054775893087753227144273395443730582269700360637936983400 : Int) * 3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688 - (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875 : Int) * 354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327) * (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) = (20179241797016502809869607704907813361943351783725840791041149245215366375885168551927885912036484974123824354751713679839226791163123055523113286361556644825 : Int) * 354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 * 3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) = N3.frac (20179241797016502809869607704907813361943351783725840791041149245215366375885168551927885912036484974123824354751713679839226791163123055523113286361556644825) (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G012082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((20179241797016502809869607704907813361943351783725840791041149245215366375885168551927885912036484974123824354751713679839226791163123055523113286361556644825 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976) * (22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 : Int) = (79234101790725742348191173256327620908620940169328006400301048147315747566318764120016210982652722499531784431278340941374849038178144286868994963201347347926932895260086921 : Int) * 233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) + ((q11EdgeS000G012082F03LogK : Rat) * L2.lo)) = N3.frac (79234101790725742348191173256327620908620940169328006400301048147315747566318764120016210982652722499531784431278340941374849038178144286868994963201347347926932895260086921) (22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30624429843514341915413072584338688238663309600762589922989120512376210444085054775893087753227144273395443730582269700360637936983400 : Int) * 3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688 + (10808401336495346236726192668032792844511099471655142528058038052745822006790969584292705005824024959543236783352576336233317852020263671875 : Int) * 354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327) * (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) = (20179241797016504474363413525191133817777022660775938845750467880107315696823028674784474957845800955200395251651557449497691427459878835454062497482162113575 : Int) * 354977948359054990560951754074004720890347667861840338209474094237937891531065479018189103167477095479142079666637782969375307972837327 * 3037718193310524806654510311003140807146006339747893052571651045324009683366736762257369414636167376476194858142025387546082210825768291348690850322409586688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) = N3.frac (20179241797016504474363413525191133817777022660775938845750467880107315696823028674784474957845800955200395251651557449497691427459878835454062497482162113575) (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198579930726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20179241797016504474363413525191133817777022660775938845750467880107315696823028674784474957845800955200395251651557449497691427459878835454062497482162113575 : Int) * 1198579930726 + (1 : Int) * 233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976) * (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) = (20179241797211655665275838235581518007009878345892566203899136615977174312133257831469930522699266092768124421048291488832812817556699663267600337583673510951 : Int) * 233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 * 1198579930726 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) + ((q11EdgeS000G012082F03LogUp - q11EdgeS000G012082F03LogDown) / q11EdgeS000G012082F03LogDown)) = N3.frac (20179241797211655665275838235581518007009878345892566203899136615977174312133257831469930522699266092768124421048291488832812817556699663267600337583673510951) (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G012082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((20179241797211655665275838235581518007009878345892566203899136615977174312133257831469930522699266092768124421048291488832812817556699663267600337583673510951 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976) * (22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 : Int) = (79234101790744353574900133983551804629746401083167626477778426974560005184411126994237229615423163056259516831307666641079679307684432470267215855381793749360424218480733559 : Int) * 233904300884910410112397293947241842150242488160587765048017130489948745619238730693817444926984887988667004076935954841048330233584158433849195474825538174976 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) + ((q11EdgeS000G012082F03LogUp - q11EdgeS000G012082F03LogDown) / q11EdgeS000G012082F03LogDown)) + ((q11EdgeS000G012082F03LogK : Rat) * L2.hi)) = N3.frac (79234101790744353574900133983551804629746401083167626477778426974560005184411126994237229615423163056259516831307666641079679307684432470267215855381793749360424218480733559) (22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905473285747 : Int) * 22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 ≤ (79234101790725742348191173256327620908620940169328006400301048147315747566318764120016210982652722499531784431278340941374849038178144286868994963201347347926932895260086921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 947265655713293499156496189809353497605500703495535601390317682835985671749270470089664234361131879676289982437569333301189147606500763616848941030139578538685391957917696 rfl
  have hInt114 : (79234101790725742348191173256327620908620940169328006400301048147315747566318764120016210982652722499531784431278340941374849038178144286868994963201347347926932895260086921 : Int) * 1099511627776 < ((3905473285747 : Int)+1) * 22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21359586769376581732814986463545466958922446546926728979147204679868171739753446614205364922036200119975333178586138518208699523656636904406183769505438021461314608042082303 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) + ((q11EdgeS000G012082F03LogK : Rat) * L2.lo))) = N3.frac (3905473285747) 1099511627776 := root129_rdn_cert (3905473285747 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905473285748 : Int)-1) * 22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 < (79234101790744353574900133983551804629746401083167626477778426974560005184411126994237229615423163056259516831307666641079679307684432470267215855381793749360424218480733559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21410525829390870094675457477345721591670658292059565762521907700258437420571415380342737298717851077255380200565661687956885543538373147350461699489724175644017150639734783 rfl
  have hInt118 : (79234101790744353574900133983551804629746401083167626477778426974560005184411126994237229615423163056259516831307666641079679307684432470267215855381793749360424218480733559 : Int) * 1099511627776 ≤ (3905473285748 : Int) * 22306852425089875231971482653354820456527947250422264580537522362704157411502717084295029156397331999651623161023707851509888671263137668023032710535577600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 896326595699005137296025176009098864857288958362698818015614662445719990931301703952291857679480922396242960458046163553003127724764520672571011045853424355982849360265216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) + ((q11EdgeS000G012082F03LogUp - q11EdgeS000G012082F03LogDown) / q11EdgeS000G012082F03LogDown)) + ((q11EdgeS000G012082F03LogK : Rat) * L2.hi))) = N3.frac (3905473285748) 1099511627776 := root129_rup_cert (3905473285748 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G012082F03LogPositive.lo = N3.frac (3905473285747) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G012082F03LogPositive.hi = N3.frac (976368321437) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905473285747 : Int) * 1099511627776 = (3905473285747 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) + ((q11EdgeS000G012082F03LogK : Rat) * L2.lo))) = q11EdgeS000G012082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905473285748 : Int) * 274877906944 = (976368321437 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F03LogY * q11EdgeS000G012082F03LogP6) / ((1 : Rat) - (q11EdgeS000G012082F03LogY ^ 2))))) + ((q11EdgeS000G012082F03LogUp - q11EdgeS000G012082F03LogDown) / q11EdgeS000G012082F03LogDown)) + ((q11EdgeS000G012082F03LogK : Rat) * L2.hi))) = q11EdgeS000G012082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G012082F03LogValue : QI := ⟨((3905473285747 : Rat) / 1099511627776), ((976368321437 : Rat) / 274877906944)⟩
theorem q11EdgeS000G012082F03LogValue_exact : logI q11EdgeS000G012082F03LogArgument = q11EdgeS000G012082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082F03LogArgument q11EdgeS000G012082F03LogK q11EdgeS000G012082F03LogPositive q11EdgeS000G012082F03LogValue q11EdgeS000G012082F03LogK_exact q11EdgeS000G012082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F03LogArgument = N3.frac (54515125892153837721322559870370249519008761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (54515125892153837721322559870370249519008761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54515125892153837721322559870370249519008760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F03LogPositive.lo = N3.frac (3905473285747) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G012082F03LogPositive.hi = N3.frac (976368321437) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G012082F03LogValue.lo = N3.frac (3905473285747) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G012082F03LogValue.hi = N3.frac (976368321437) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905473285747 : Int) * 1099511627776 = (3905473285747 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G012082F03LogPositive.lo = q11EdgeS000G012082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (976368321437 : Int) * 274877906944 = (976368321437 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G012082F03LogPositive.hi = q11EdgeS000G012082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082F03AtanMagnitude : Rat := ((7383384906644934848181 : Rat) / 27444716825000000000)
def q11EdgeS000G012082F03AtanReduced : Rat := ((27444716825000000000 : Rat) / 7383384906644934848181)
def q11EdgeS000G012082F03AtanRatio : Rat := ((27444716825000000000 : Rat) / 7383384906644934848181)
def q11EdgeS000G012082F03AtanDown : Rat := ((2043492629 : Rat) / 549755813888)
def q11EdgeS000G012082F03AtanUp : Rat := ((4086985259 : Rat) / 1099511627776)
def q11EdgeS000G012082F03AtanIndex : Nat := 0
theorem q11EdgeS000G012082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082F03AtanArgument = q11EdgeS000G012082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082F03AtanArgument = N3.frac (7383384906644934848181) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (7383384906644934848181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383384906644934848181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082F03AtanMagnitude = N3.frac (7383384906644934848181) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7383384906644934848181 : Int) * 27444716825000000000 = (7383384906644934848181 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082F03AtanArgument = q11EdgeS000G012082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082F03AtanMagnitude = q11EdgeS000G012082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G012082F03AtanMagnitude = N3.frac (7383384906644934848181) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (7383384906644934848181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7355940189819934848180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (7383384906644934848181 : Int) = (27444716825000000000 : Int) * 1 * (7383384906644934848181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082F03AtanMagnitude) = N3.frac (27444716825000000000) (7383384906644934848181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082F03AtanReduced = N3.frac (27444716825000000000) (7383384906644934848181) := rfl
  have hInt14 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 7383384906644934848181 = (27444716825000000000 : Int) * 7383384906644934848181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082F03AtanMagnitude) = q11EdgeS000G012082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082F03AtanIndex_exact : atIdx q11EdgeS000G012082F03AtanReduced = q11EdgeS000G012082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G012082F03AtanReduced = N3.frac (27444716825000000000) (7383384906644934848181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7383384906644934848181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7383384906644934848180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 7383384906644934848181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7163827172044934848180 rfl
  have hBridge13 : q11EdgeS000G012082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082F03AtanIndex]
theorem q11EdgeS000G012082F03AtanRatio_exact : (q11EdgeS000G012082F03AtanReduced - (q11EdgeS000G012082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082F03AtanReduced * ((q11EdgeS000G012082F03AtanIndex : Rat) / 4)) = q11EdgeS000G012082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G012082F03AtanReduced = N3.frac (27444716825000000000) (7383384906644934848181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 7383384906644934848181) * (7383384906644934848181 : Int) = (27444716825000000000 : Int) * 7383384906644934848181 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082F03AtanReduced - ((q11EdgeS000G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (7383384906644934848181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7383384906644934848181 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082F03AtanReduced * ((q11EdgeS000G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082F03AtanReduced * ((q11EdgeS000G012082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (7383384906644934848181 : Int) = (27444716825000000000 : Int) * 7383384906644934848181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F03AtanReduced - ((q11EdgeS000G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F03AtanReduced * ((q11EdgeS000G012082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (7383384906644934848181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082F03AtanRatio = N3.frac (27444716825000000000) (7383384906644934848181) := rfl
  have hInt35 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7383384906644934848181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 7383384906644934848181 = (27444716825000000000 : Int) * 7383384906644934848181 := rfl
  have hBridge38 : ((q11EdgeS000G012082F03AtanReduced - ((q11EdgeS000G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F03AtanReduced * ((q11EdgeS000G012082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082F03AtanDown_exact : rdn q11EdgeS000G012082F03AtanRatio = q11EdgeS000G012082F03AtanDown := by
  have hBridge1 : q11EdgeS000G012082F03AtanRatio = N3.frac (27444716825000000000) (7383384906644934848181) := rfl
  have hInt2 : 0 < (7383384906644934848181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4086985258 : Int) * 7383384906644934848181 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2509569566313784884302 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((4086985258 : Int)+1) * 7383384906644934848181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4873815340331149963878 rfl
  have hBridge5 : (rdn q11EdgeS000G012082F03AtanRatio) = N3.frac (4086985258) 1099511627776 := root129_rdn_cert (4086985258 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4086985258 : Int) * 549755813888 = (2043492629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082F03AtanRatio) = q11EdgeS000G012082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082F03AtanUp_exact : rup q11EdgeS000G012082F03AtanRatio = q11EdgeS000G012082F03AtanUp := by
  have hBridge1 : q11EdgeS000G012082F03AtanRatio = N3.frac (27444716825000000000) (7383384906644934848181) := rfl
  have hInt2 : 0 < (7383384906644934848181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4086985259 : Int)-1) * 7383384906644934848181 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2509569566313784884301 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (4086985259 : Int) * 7383384906644934848181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4873815340331149963879 rfl
  have hBridge5 : (rup q11EdgeS000G012082F03AtanRatio) = N3.frac (4086985259) 1099511627776 := root129_rup_cert (4086985259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F03AtanUp = N3.frac (4086985259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4086985259 : Int) * 1099511627776 = (4086985259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082F03AtanRatio) = q11EdgeS000G012082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082F03AtanH0 : Rat := ((8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G012082F03AtanH1 : Rat := ((9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G012082F03AtanH2 : Rat := ((19131452062862491374957614807130886284961097915290653909814500073335779917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G012082F03AtanH3 : Rat := ((9042944202163365212090880751324568708310320930959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G012082F03AtanH4 : Rat := ((3324508421181107234457215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G012082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F03AtanP1 : Rat := ((4175862124777331641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G012082F03AtanP2 : Rat := ((17437824485149850891481575448099752881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G012082F03AtanP3 : Rat := ((72817950806052035524497058881948771793864470482682207721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G012082F03AtanP4 : Rat := ((304077722774891662314175443840175257922697041934407811722723682013267800161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G012082F03AtanP5 : Rat := ((1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G012082F03AtanP6 : Rat := ((5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G012082F03AtanH6_exact : hsum (-q11EdgeS000G012082F03AtanDown ^ 2) 6 0 = q11EdgeS000G012082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge8 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (-4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082F03AtanH5_exact : hsum (-q11EdgeS000G012082F03AtanDown ^ 2) 5 1 = q11EdgeS000G012082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge8 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (-4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4175862124777331641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH6)) = q11EdgeS000G012082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F03AtanDown ^ 2) 5 0 q11EdgeS000G012082F03AtanH6 q11EdgeS000G012082F03AtanH5 q11EdgeS000G012082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_57c52230c381ab96 : q11EdgeS000G012082F03AtanH4 = N3.frac (3324508421181107234457215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanH4_exact : hsum (-q11EdgeS000G012082F03AtanDown ^ 2) 4 2 = q11EdgeS000G012082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge8 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (-4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F03AtanH4 = N3.frac (3324508421181107234457215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_57c52230c381ab96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4175862124777331641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4175862124777331641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH5) = N3.frac (-4175862124777331641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4175862124777331641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324508421181107234457215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH5)) = N3.frac (3324508421181107234457215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324508421181107234457215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324508421181107234457215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH5)) = q11EdgeS000G012082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F03AtanDown ^ 2) 4 1 q11EdgeS000G012082F03AtanH5 q11EdgeS000G012082F03AtanH4 q11EdgeS000G012082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2196dcfc3401fdb9 : q11EdgeS000G012082F03AtanH3 = N3.frac (9042944202163365212090880751324568708310320930959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanH3_exact : hsum (-q11EdgeS000G012082F03AtanDown ^ 2) 3 3 = q11EdgeS000G012082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge8 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (-4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F03AtanH3 = N3.frac (9042944202163365212090880751324568708310320930959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2196dcfc3401fdb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F03AtanH4 = N3.frac (3324508421181107234457215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_57c52230c381ab96
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4175862124777331641 : Int) * (3324508421181107234457215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13882688799513470631307301061782258680239815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH4) = N3.frac (-13882688799513470631307301061782258680239815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13882688799513470631307301061782258680239815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042944202163365212090880751324568708310320930959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH4)) = N3.frac (9042944202163365212090880751324568708310320930959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042944202163365212090880751324568708310320930959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042944202163365212090880751324568708310320930959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH4)) = q11EdgeS000G012082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F03AtanDown ^ 2) 3 2 q11EdgeS000G012082F03AtanH4 q11EdgeS000G012082F03AtanH3 q11EdgeS000G012082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7deb6335bb5475f3 : q11EdgeS000G012082F03AtanH2 = N3.frac (19131452062862491374957614807130886284961097915290653909814500073335779917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanH2_exact : hsum (-q11EdgeS000G012082F03AtanDown ^ 2) 2 4 = q11EdgeS000G012082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge8 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (-4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F03AtanH2 = N3.frac (19131452062862491374957614807130886284961097915290653909814500073335779917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7deb6335bb5475f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F03AtanH3 = N3.frac (9042944202163365212090880751324568708310320930959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2196dcfc3401fdb9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4175862124777331641 : Int) * (9042944202163365212090880751324568708310320930959 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-37762088190288762305688620205653846675231113131524219203415007173719 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH3) = N3.frac (-37762088190288762305688620205653846675231113131524219203415007173719) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-37762088190288762305688620205653846675231113131524219203415007173719 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131452062862491374957614807130886284961097915290653909814500073335779917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH3)) = N3.frac (19131452062862491374957614807130886284961097915290653909814500073335779917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131452062862491374957614807130886284961097915290653909814500073335779917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131452062862491374957614807130886284961097915290653909814500073335779917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH3)) = q11EdgeS000G012082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F03AtanDown ^ 2) 2 3 q11EdgeS000G012082F03AtanH3 q11EdgeS000G012082F03AtanH2 q11EdgeS000G012082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a2b86044e302647 : q11EdgeS000G012082F03AtanH1 = N3.frac (9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanH1_exact : hsum (-q11EdgeS000G012082F03AtanDown ^ 2) 1 5 = q11EdgeS000G012082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge8 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (-4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F03AtanH1 = N3.frac (9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a2b86044e302647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F03AtanH2 = N3.frac (19131452062862491374957614807130886284961097915290653909814500073335779917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7deb6335bb5475f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4175862124777331641 : Int) * (19131452062862491374957614807130886284961097915290653909814500073335779917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-79890306061300627779699921356323582171393069935590805976841445717917277037000885854896453797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH2) = N3.frac (-79890306061300627779699921356323582171393069935590805976841445717917277037000885854896453797) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-79890306061300627779699921356323582171393069935590805976841445717917277037000885854896453797 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH2)) = N3.frac (9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH2)) = q11EdgeS000G012082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F03AtanDown ^ 2) 1 4 q11EdgeS000G012082F03AtanH2 q11EdgeS000G012082F03AtanH1 q11EdgeS000G012082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a9463987c88ca5a1 : q11EdgeS000G012082F03AtanH0 = N3.frac (8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanH0_exact : hsum (-q11EdgeS000G012082F03AtanDown ^ 2) 0 6 = q11EdgeS000G012082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge8 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (-4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F03AtanH0 = N3.frac (8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a9463987c88ca5a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F03AtanH1 = N3.frac (9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a2b86044e302647
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4175862124777331641 : Int) * (9636892869415232235177884638460802630972999401156368898603527287595937486147337355663056081717083 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-40242335933927808067866930047956822358243124889274921736242963626625172839529669778003997312188379810540462226123203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH1) = N3.frac (-40242335933927808067866930047956822358243124889274921736242963626625172839529669778003997312188379810540462226123203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-40242335933927808067866930047956822358243124889274921736242963626625172839529669778003997312188379810540462226123203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH1)) = N3.frac (8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F03AtanDown ^ 2)) * q11EdgeS000G012082F03AtanH1)) = q11EdgeS000G012082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F03AtanDown ^ 2) 0 5 q11EdgeS000G012082F03AtanH1 q11EdgeS000G012082F03AtanH0 q11EdgeS000G012082F03AtanH1_exact hBridge33
theorem q11EdgeS000G012082F03AtanP0_exact : (q11EdgeS000G012082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_30d24eb8769d1c5f : q11EdgeS000G012082F03AtanP1 = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanP1_exact : (q11EdgeS000G012082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G012082F03AtanP1 = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30d24eb8769d1c5f
  have hBridge2 : q11EdgeS000G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge10 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4175862124777331641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F03AtanP0 * (q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4175862124777331641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4175862124777331641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F03AtanP0 * (q11EdgeS000G012082F03AtanDown ^ 2)) = q11EdgeS000G012082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03AtanDown ^ 2) 0 q11EdgeS000G012082F03AtanP0 q11EdgeS000G012082F03AtanP1 q11EdgeS000G012082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a6d860b9abda5f2c : q11EdgeS000G012082F03AtanP2 = N3.frac (17437824485149850891481575448099752881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanP2_exact : (q11EdgeS000G012082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G012082F03AtanP2 = N3.frac (17437824485149850891481575448099752881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a6d860b9abda5f2c
  have hBridge2 : q11EdgeS000G012082F03AtanP1 = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30d24eb8769d1c5f
  have hBridge3 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge10 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4175862124777331641 : Int) * (4175862124777331641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17437824485149850891481575448099752881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F03AtanP1 * (q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (17437824485149850891481575448099752881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17437824485149850891481575448099752881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17437824485149850891481575448099752881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F03AtanP1 * (q11EdgeS000G012082F03AtanDown ^ 2)) = q11EdgeS000G012082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03AtanDown ^ 2) 1 q11EdgeS000G012082F03AtanP1 q11EdgeS000G012082F03AtanP2 q11EdgeS000G012082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3d640f1e00275d5a : q11EdgeS000G012082F03AtanP3 = N3.frac (72817950806052035524497058881948771793864470482682207721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanP3_exact : (q11EdgeS000G012082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G012082F03AtanP3 = N3.frac (72817950806052035524497058881948771793864470482682207721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d640f1e00275d5a
  have hBridge2 : q11EdgeS000G012082F03AtanP2 = N3.frac (17437824485149850891481575448099752881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a6d860b9abda5f2c
  have hBridge3 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge10 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17437824485149850891481575448099752881 : Int) * (4175862124777331641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (72817950806052035524497058881948771793864470482682207721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F03AtanP2 * (q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (72817950806052035524497058881948771793864470482682207721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72817950806052035524497058881948771793864470482682207721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (72817950806052035524497058881948771793864470482682207721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F03AtanP2 * (q11EdgeS000G012082F03AtanDown ^ 2)) = q11EdgeS000G012082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03AtanDown ^ 2) 2 q11EdgeS000G012082F03AtanP2 q11EdgeS000G012082F03AtanP3 q11EdgeS000G012082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2ece55a33d7d0d50 : q11EdgeS000G012082F03AtanP4 = N3.frac (304077722774891662314175443840175257922697041934407811722723682013267800161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanP4_exact : (q11EdgeS000G012082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G012082F03AtanP4 = N3.frac (304077722774891662314175443840175257922697041934407811722723682013267800161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2ece55a33d7d0d50
  have hBridge2 : q11EdgeS000G012082F03AtanP3 = N3.frac (72817950806052035524497058881948771793864470482682207721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d640f1e00275d5a
  have hBridge3 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge10 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72817950806052035524497058881948771793864470482682207721 : Int) * (4175862124777331641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (304077722774891662314175443840175257922697041934407811722723682013267800161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F03AtanP3 * (q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (304077722774891662314175443840175257922697041934407811722723682013267800161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304077722774891662314175443840175257922697041934407811722723682013267800161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (304077722774891662314175443840175257922697041934407811722723682013267800161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F03AtanP3 * (q11EdgeS000G012082F03AtanDown ^ 2)) = q11EdgeS000G012082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03AtanDown ^ 2) 3 q11EdgeS000G012082F03AtanP3 q11EdgeS000G012082F03AtanP4 q11EdgeS000G012082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0eb0e19304cf771e : q11EdgeS000G012082F03AtanP5 = N3.frac (1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanP5_exact : (q11EdgeS000G012082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G012082F03AtanP5 = N3.frac (1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0eb0e19304cf771e
  have hBridge2 : q11EdgeS000G012082F03AtanP4 = N3.frac (304077722774891662314175443840175257922697041934407811722723682013267800161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2ece55a33d7d0d50
  have hBridge3 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge10 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304077722774891662314175443840175257922697041934407811722723682013267800161 : Int) * (4175862124777331641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F03AtanP4 * (q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F03AtanP4 * (q11EdgeS000G012082F03AtanDown ^ 2)) = q11EdgeS000G012082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03AtanDown ^ 2) 4 q11EdgeS000G012082F03AtanP4 q11EdgeS000G012082F03AtanP5 q11EdgeS000G012082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df61a6cd68f9792a : q11EdgeS000G012082F03AtanP6 = N3.frac (5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanP6_exact : (q11EdgeS000G012082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G012082F03AtanP6 = N3.frac (5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df61a6cd68f9792a
  have hBridge2 : q11EdgeS000G012082F03AtanP5 = N3.frac (1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0eb0e19304cf771e
  have hBridge3 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043492629 : Int) * (2043492629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4175862124777331641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F03AtanDown ^ 2) = (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanDown) := pow_two q11EdgeS000G012082F03AtanDown
  have hBridge10 : (q11EdgeS000G012082F03AtanDown ^ 2) = N3.frac (4175862124777331641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1269786645524211506097313033686972824403508272309381616095364052486668908890056644835610194201 : Int) * (4175862124777331641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F03AtanP5 * (q11EdgeS000G012082F03AtanDown ^ 2)) = N3.frac (5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F03AtanP5 * (q11EdgeS000G012082F03AtanDown ^ 2)) = q11EdgeS000G012082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F03AtanDown ^ 2) 5 q11EdgeS000G012082F03AtanP5 q11EdgeS000G012082F03AtanP6 q11EdgeS000G012082F03AtanP5_exact hBridge19
def q11EdgeS000G012082F03AtanSeries : QI := ⟨((70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Rat) / (45045 * 2 ^ 507)), ((70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G012082F03AtanShifted : QI := ⟨((70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Rat) / (45045 * 2 ^ 507)), ((70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G012082F03AtanPositive : QI := ⟨((564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G012082F03AtanValue : QI := ⟨((861510929871 : Rat) / 549755813888), ((53844433117 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_5776c895d6a2a800 : q11EdgeS000G012082F03AtanSeries.lo = N3.frac (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bd642bb679f8480 : q11EdgeS000G012082F03AtanSeries.hi = N3.frac (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanSeries_exact : atser q11EdgeS000G012082F03AtanRatio = q11EdgeS000G012082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082F03AtanRatio q11EdgeS000G012082F03AtanDown q11EdgeS000G012082F03AtanUp q11EdgeS000G012082F03AtanH0 q11EdgeS000G012082F03AtanP6 q11EdgeS000G012082F03AtanSeries
    q11EdgeS000G012082F03AtanDown_exact q11EdgeS000G012082F03AtanUp_exact q11EdgeS000G012082F03AtanH0_exact q11EdgeS000G012082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F03AtanDown = N3.frac (2043492629) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G012082F03AtanUp = N3.frac (4086985259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082F03AtanH0 = N3.frac (8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a9463987c88ca5a1
  have hBridge7 : q11EdgeS000G012082F03AtanP6 = N3.frac (5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df61a6cd68f9792a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2043492629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2043492629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2043492629 : Int) * (8737748651776505782306932065677799840592124737493528178162477302361904634874381895517449680685966704125467282668213392957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (17855524963959977321520094291816327863187381896516584767278821131756356411766735744420956563360176623619816283313153521106710013953 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanH0) = N3.frac (17855524963959977321520094291816327863187381896516584767278821131756356411766735744420956563360176623619816283313153521106710013953) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2043492629 : Int) * (5302453959592614290161985190810671735810495952973408631985865990104870062974266896954732036705259390418592013841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10835525582039371144786083953428766226667383820735491172468090782961088910690680220605697463677355009853426004842349477989 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanP6) = N3.frac (10835525582039371144786083953428766226667383820735491172468090782961088910690680220605697463677355009853426004842349477989) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10835525582039371144786083953428766226667383820735491172468090782961088910690680220605697463677355009853426004842349477989 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10835525582039371144786083953428766226667383820735491172468090782961088910690680220605697463677355009853426004842349477989 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanP6) / (13 : Rat)) = N3.frac (10835525582039371144786083953428766226667383820735491172468090782961088910690680220605697463677355009853426004842349477989) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((17855524963959977321520094291816327863187381896516584767278821131756356411766735744420956563360176623619816283313153521106710013953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10835525582039371144786083953428766226667383820735491172468090782961088910690680220605697463677355009853426004842349477989 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanH0) - ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanP6) / (13 : Rat))) = N3.frac (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((17855524963959977321520094291816327863187381896516584767278821131756356411766735744420956563360176623619816283313153521106710013953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10835525582039371144786083953428766226667383820735491172468090782961088910690680220605697463677355009853426004842349477989 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (70154516743040559827349137967469796367709440300446592847237871054326542186179496510946961219757668223442338623459767885854845378671810255381695716755871501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanH0) + ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanP6) / (13 : Rat))) = N3.frac (70154516743040559827349137967469796367709440300446592847237871054326542186179496510946961219757668223442338623459767885854845378671810255381695716755871501) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4086985259 : Int) * 549755813888 - (2043492629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G012082F03AtanUp - q11EdgeS000G012082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((70154516743040559827349137967469796367709440300446592847237871054326542186179496510946961219757668223442338623459767885854845378671810255381695716755871501 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanH0) + ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F03AtanUp - q11EdgeS000G012082F03AtanDown)) = N3.frac (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082F03AtanSeries.lo = N3.frac (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5776c895d6a2a800
  have hBridge52 : q11EdgeS000G012082F03AtanSeries.hi = N3.frac (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bd642bb679f8480
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanH0) - ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanP6) / (13 : Rat))) = q11EdgeS000G012082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanH0) + ((q11EdgeS000G012082F03AtanDown * q11EdgeS000G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F03AtanUp - q11EdgeS000G012082F03AtanDown)) = q11EdgeS000G012082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_62697dfe9626110d : q11EdgeS000G012082F03AtanShifted.lo = N3.frac (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7ffa009d664d69c : q11EdgeS000G012082F03AtanShifted.hi = N3.frac (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanShifted_exact : atanS q11EdgeS000G012082F03AtanReduced = q11EdgeS000G012082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082F03AtanReduced q11EdgeS000G012082F03AtanRatio q11EdgeS000G012082F03AtanIndex q11EdgeS000G012082F03AtanSeries q11EdgeS000G012082F03AtanShifted
    q11EdgeS000G012082F03AtanIndex_exact q11EdgeS000G012082F03AtanRatio_exact q11EdgeS000G012082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F03AtanSeries.lo = N3.frac (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5776c895d6a2a800
  have hBridge5 : q11EdgeS000G012082F03AtanSeries.hi = N3.frac (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bd642bb679f8480
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082F03AtanSeries.lo) = N3.frac (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082F03AtanSeries.hi) = N3.frac (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082F03AtanShifted.lo = N3.frac (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62697dfe9626110d
  have hBridge17 : q11EdgeS000G012082F03AtanShifted.hi = N3.frac (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7ffa009d664d69c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082F03AtanSeries.lo) = q11EdgeS000G012082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082F03AtanSeries.hi) = q11EdgeS000G012082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f099ba3c7baafe86 : q11EdgeS000G012082F03AtanPositive.lo = N3.frac (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c877bcf011c8f146 : q11EdgeS000G012082F03AtanPositive.hi = N3.frac (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F03AtanPositive_exact : atanP q11EdgeS000G012082F03AtanMagnitude = q11EdgeS000G012082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082F03AtanMagnitude q11EdgeS000G012082F03AtanReduced q11EdgeS000G012082F03AtanShifted q11EdgeS000G012082F03AtanPositive
    q11EdgeS000G012082F03AtanReduced_exact q11EdgeS000G012082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F03AtanMagnitude = N3.frac (7383384906644934848181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (7383384906644934848181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7355940189819934848180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082F03AtanShifted.lo = N3.frac (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62697dfe9626110d
  have hBridge24 : q11EdgeS000G012082F03AtanShifted.hi = N3.frac (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7ffa009d664d69c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (70154516760205985053055176793468825568885365134729503410756380025328827982850012865333721761544678527701981670443948075352374837695913534736375991612053261 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F03AtanShifted.hi) = N3.frac (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (70154516743040559827349137967394706175425907458413225285440609704375737216301799557121757350631747877291252209530970402431561308453526013168138234873407731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F03AtanShifted.lo) = N3.frac (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082F03AtanPositive.lo = N3.frac (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f099ba3c7baafe86
  have hBridge46 : q11EdgeS000G012082F03AtanPositive.hi = N3.frac (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c877bcf011c8f146
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F03AtanShifted.hi) = q11EdgeS000G012082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F03AtanShifted.lo) = q11EdgeS000G012082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082F03AtanValue_exact : atanI q11EdgeS000G012082F03AtanArgument = q11EdgeS000G012082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082F03AtanArgument q11EdgeS000G012082F03AtanMagnitude q11EdgeS000G012082F03AtanPositive q11EdgeS000G012082F03AtanValue
    q11EdgeS000G012082F03AtanMagnitude_exact q11EdgeS000G012082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F03AtanArgument = N3.frac (7383384906644934848181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (7383384906644934848181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383384906644934848181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F03AtanPositive.lo = N3.frac (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f099ba3c7baafe86
  have hBridge10 : q11EdgeS000G012082F03AtanPositive.hi = N3.frac (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c877bcf011c8f146
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723021859742 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230077756120792439508897114731995066811137537979675312199218628000030682167459557738937405899700354060980380344766256186476625067600708960494431977565265742201263275114496 rfl
  have hInt13 : (564125116265663720804449933373913597093597195371592263997757053339302465999099123048280370546232435824875723945747528319735355776801322337844018023319531922200406975882471 : Int) * 1099511627776 < ((1723021859742 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 129907302308606267851318046141049864369523206561364369056335228630560984968889478698359716436286835291709294182884972814036537337451555517257480925909934257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G012082F03AtanPositive.lo) = N3.frac (1723021859742) 1099511627776 := root129_rdn_cert (1723021859742 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723021859744 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 230077758099831227354205083713975239044073834289428778352652163305431283110225770439732494911723259499425846089622125549168011020672997639404470390835007210190240871350271 rfl
  have hInt17 : (564125116265991125309608814789909965771417319059493184266096952412672815825332111854066155961895277859372594869715996097723642664325335691128448721757197219694452184931097 : Int) * 1099511627776 ≤ (1723021859744 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 129907300329567480006010077159069692136586910251610902902901693325160384026123265997564627424263929853263828438029103451345151384379266838347442512640192789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G012082F03AtanPositive.hi) = N3.frac (1723021859744) 1099511627776 := root129_rup_cert (1723021859744 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082F03AtanValue.lo = N3.frac (861510929871) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082F03AtanValue.hi = N3.frac (53844433117) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723021859742 : Int) * 549755813888 = (861510929871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082F03AtanPositive.lo) = q11EdgeS000G012082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723021859744 : Int) * 34359738368 = (53844433117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082F03AtanPositive.hi) = q11EdgeS000G012082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082F03 : EV := ⟨⟨((158659829071 : Rat) / 34359738368), ((1269278632569 : Rat) / 274877906944)⟩, ⟨((3905473285747 : Rat) / 2199023255552), ((976368321437 : Rat) / 549755813888)⟩, ⟨((861510929871 : Rat) / 549755813888), ((53844433117 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS000G012082F03AtU_exact : edge q11EdgeS000G012082F03U q11EdgeS000G012082Y = q11EdgeS000G012082F03 := by
  refine q11Edge082_exact q11EdgeS000G012082F03U q11EdgeS000G012082Y q11EdgeS000G012082F03LogArgument q11EdgeS000G012082F03AtanArgument q11EdgeS000G012082F03LogValue q11EdgeS000G012082F03AtanValue q11EdgeS000G012082F03
    q11EdgeS000G012082F03LogArgument_exact q11EdgeS000G012082F03AtanArgument_exact q11EdgeS000G012082F03LogValue_exact q11EdgeS000G012082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F03U = N3.frac (7383384906644934848181) (1250114904365912845000) := rfl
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
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (7383384906644934848181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383384906644934848181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082F03LogValue.lo = N3.frac (3905473285747) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G012082F03LogValue.hi = N3.frac (976368321437) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905473285747 : Int) * (2199023255552 : Int) = (3905473285747 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.lo) = N3.frac (3905473285747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (976368321437 : Int) * (549755813888 : Int) = (976368321437 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.hi) = N3.frac (976368321437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082F03AtanValue.lo = N3.frac (861510929871) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082F03AtanValue.hi = N3.frac (53844433117) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905473285747 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706450030195 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706450030195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7383384906644934848181 : Int) * (1706450030195 : Int) * (549806349362561360533638873088000 : Int) = (2519875479377111265564455038165059 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.lo) - (1 : Rat))) = N3.frac (2519875479377111265564455038165059) (549806349362561360533638873088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (861510929871 : Int) * (2147681052197505314584526848 : Int) = (73887260974850089936171875 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082F03AtanValue.lo) = N3.frac (73887260974850089936171875) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2519875479377111265564455038165059 : Int) * 2147681052197505314584526848 + (73887260974850089936171875 : Int) * 549806349362561360533638873088000) * (549806349362561360533638873088000 : Int) = (2538790618186672888588115038165059 : Int) * 549806349362561360533638873088000 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F03AtanValue.lo)) = N3.frac (2538790618186672888588115038165059) (549806349362561360533638873088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((976368321437 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426612507549 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.hi) - (1 : Rat)) = N3.frac (426612507549) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687257936703201700667048591360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7383384906644934848181 : Int) * (426612507549 : Int) * (687257936703201700667048591360000 : Int) = (3149844349223234928182230031418369 : Int) * 1250114904365912845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.hi) - (1 : Rat))) = N3.frac (3149844349223234928182230031418369) (687257936703201700667048591360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134230065762344082161532928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (53844433117 : Int) * (134230065762344082161532928 : Int) = (4617953810933490917265625 : Int) * 250022980873182569 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082F03AtanValue.hi) = N3.frac (4617953810933490917265625) (134230065762344082161532928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687257936703201700667048591360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134230065762344082161532928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23698549541489713816105123840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3149844349223234928182230031418369 : Int) * 134230065762344082161532928 + (4617953810933490917265625 : Int) * 687257936703201700667048591360000) * (23698549541489713816105123840000 : Int) = (109430630094317737988918276945461 : Int) * 687257936703201700667048591360000 * 134230065762344082161532928 := rfl
  have hBridge77 : ((q11EdgeS000G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F03AtanValue.hi)) = N3.frac (109430630094317737988918276945461) (23698549541489713816105123840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549806349362561360533638873088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5077114530272 : Int) * 549806349362561360533638873088000 ≤ (2538790618186672888588115038165059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402168552643093627347843137142784 rfl
  have hInt80 : (2538790618186672888588115038165059 : Int) * 1099511627776 < ((5077114530272 : Int)+1) * 549806349362561360533638873088000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147637796719467733185795735945215 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F03AtanValue.lo))) = N3.frac (5077114530272) 1099511627776 := root129_rdn_cert (5077114530272 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23698549541489713816105123840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5077114530276 : Int)-1) * 23698549541489713816105123840000 < (109430630094317737988918276945461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17263519147063778798693028724735 rfl
  have hInt84 : (109430630094317737988918276945461 : Int) * 1099511627776 ≤ (5077114530276 : Int) * 23698549541489713816105123840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6435030394425935017412095115264 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F03AtanValue.hi))) = N3.frac (5077114530276) 1099511627776 := root129_rup_cert (5077114530276 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082F03.g.lo = N3.frac (158659829071) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5077114530272 : Int) * 34359738368 = (158659829071 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F03AtanValue.lo))) = q11EdgeS000G012082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082F03.g.hi = N3.frac (1269278632569) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5077114530276 : Int) * 274877906944 = (1269278632569 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F03AtanValue.hi))) = q11EdgeS000G012082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082F03.l.lo = N3.frac (3905473285747) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905473285747 : Int) * 2199023255552 = (3905473285747 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.lo) = q11EdgeS000G012082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082F03.l.hi = N3.frac (976368321437) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (976368321437 : Int) * 549755813888 = (976368321437 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F03LogValue.hi) = q11EdgeS000G012082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082F03.a.lo = N3.frac (861510929871) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861510929871 : Int) * 549755813888 = (861510929871 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082F03AtanValue.lo = q11EdgeS000G012082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082F03.a.hi = N3.frac (53844433117) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53844433117 : Int) * 34359738368 = (53844433117 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS000G012082F03AtanValue.hi = q11EdgeS000G012082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082F03_exact : edge (q11EdgeS000G012082X + frequencyEdge 3) q11EdgeS000G012082Y = q11EdgeS000G012082F03 := by
  rw [q11EdgeS000G012082F03U_exact]
  exact q11EdgeS000G012082F03AtU_exact

end Li2Lean.P0.Q11Data
end
