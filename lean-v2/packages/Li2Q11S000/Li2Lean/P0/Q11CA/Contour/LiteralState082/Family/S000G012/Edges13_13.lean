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
def q11EdgeS000G012082F04U : Rat := ((8633499811010847693181 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082F04LogArgument : Rat := ((74538072199205947273136641650029349113898761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082F04AtanArgument : Rat := ((89005152690833481373 : Rat) / 282935225000000000)
theorem q11EdgeS000G012082F04U_exact : q11EdgeS000G012082X + frequencyEdge 4 = q11EdgeS000G012082F04U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 2 + (9 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (8633499811010847693181 : Int) * 1250114904365912845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G012082X + frequencyEdge 4) = N3.frac (8633499811010847693181) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082F04U = N3.frac (8633499811010847693181) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8633499811010847693181 : Int) * 1250114904365912845000 = (8633499811010847693181 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X + frequencyEdge 4) = q11EdgeS000G012082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082F04LogArgument_exact : q11EdgeS000G012082F04U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082F04LogArgument := by
  have hBridge1 : q11EdgeS000G012082F04U = N3.frac (8633499811010847693181) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8633499811010847693181 : Int) * (8633499811010847693181 : Int) * (1562787274117795418332975970135994025000000 : Int) = (74537318986724342835056016650029349113898761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082F04U * q11EdgeS000G012082F04U) = N3.frac (74537318986724342835056016650029349113898761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04U ^ 2) = (q11EdgeS000G012082F04U * q11EdgeS000G012082F04U) := pow_two q11EdgeS000G012082F04U
  have hBridge8 : (q11EdgeS000G012082F04U ^ 2) = N3.frac (74537318986724342835056016650029349113898761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74537318986724342835056016650029349113898761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (74538072199205947273136641650029349113898761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082F04U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (74538072199205947273136641650029349113898761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082F04LogArgument = N3.frac (74538072199205947273136641650029349113898761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74538072199205947273136641650029349113898761 : Int) * 1562787274117795418332975970135994025000000 = (74538072199205947273136641650029349113898761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082F04U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082F04AtanArgument_exact : q11EdgeS000G012082F04U / q11EdgeS000G012082Y = q11EdgeS000G012082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G012082F04U = N3.frac (8633499811010847693181) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282935225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8633499811010847693181 : Int) * 250022980873182569 * (282935225000000000 : Int) = (89005152690833481373 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082F04U / q11EdgeS000G012082Y) = N3.frac (89005152690833481373) (282935225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082F04AtanArgument = N3.frac (89005152690833481373) (282935225000000000) := rfl
  have hInt10 : (282935225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (282935225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89005152690833481373 : Int) * 282935225000000000 = (89005152690833481373 : Int) * 282935225000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082F04U / q11EdgeS000G012082Y) = q11EdgeS000G012082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082F04LogK : Int := 6
def q11EdgeS000G012082F04LogDown : Rat := ((819404119049 : Rat) / 1099511627776)
def q11EdgeS000G012082F04LogUp : Rat := ((409702059525 : Rat) / 549755813888)
def q11EdgeS000G012082F04LogY : Rat := ((-280107508727 : Rat) / 1918915746825)
theorem q11EdgeS000G012082F04LogK_exact : logRed q11EdgeS000G012082F04LogArgument = q11EdgeS000G012082F04LogK := by
  have hBridge1 : q11EdgeS000G012082F04LogArgument = N3.frac (74538072199205947273136641650029349113898761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (329421233200078466619984308312413419422841 : Int) * 74538072199205947273136641650029349113898761 + (-15711942419085832107944732158686725861134637 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082F04LogArgument.num = (74538072199205947273136641650029349113898761 : Int) ∧ q11EdgeS000G012082F04LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (329421233200078466619984308312413419422841) (-15711942419085832107944732158686725861134637) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74538072199205947273136641650029349113898761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74538072199205947273136641650029349113898761 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74538072199205947273136641650029349113898761 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (74538072199205947273136641650029349113898761 : Int) * 1 * (50009192771769453386655231044351808800000000 : Int) = (74538072199205947273136641650029349113898761 : Int) * 1562787274117795418332975970135994025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082F04LogArgument / pow2z (5 : Int)) = N3.frac (74538072199205947273136641650029349113898761) (50009192771769453386655231044351808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50009192771769453386655231044351808800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50009192771769453386655231044351808799999999 rfl
  have hInt41 : (4 : Int) * 50009192771769453386655231044351808800000000 < (74538072199205947273136641650029349113898761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23577445510540028272789000772680812141696282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G012082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G012082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74538072199205947273136641650029349113898761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G012082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G012082F04LogDown_exact : rdn (q11EdgeS000G012082F04LogArgument / pow2z q11EdgeS000G012082F04LogK) = q11EdgeS000G012082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogArgument = N3.frac (74538072199205947273136641650029349113898761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100018385543538906773310462088703617600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74538072199205947273136641650029349113898761 : Int) * 1 * (100018385543538906773310462088703617600000000 : Int) = (74538072199205947273136641650029349113898761 : Int) * 1562787274117795418332975970135994025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F04LogArgument / pow2z q11EdgeS000G012082F04LogK) = N3.frac (74538072199205947273136641650029349113898761) (100018385543538906773310462088703617600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100018385543538906773310462088703617600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819404119049 : Int) * 100018385543538906773310462088703617600000000 ≤ (74538072199205947273136641650029349113898761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27208282505499004724467888409238270379585536 rfl
  have hInt18 : (74538072199205947273136641650029349113898761 : Int) * 1099511627776 < ((819404119049 : Int)+1) * 100018385543538906773310462088703617600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72810103038039902048842573679465347220414463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082F04LogArgument / pow2z q11EdgeS000G012082F04LogK)) = N3.frac (819404119049) 1099511627776 := root129_rdn_cert (819404119049 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F04LogDown = N3.frac (819404119049) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819404119049 : Int) * 1099511627776 = (819404119049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082F04LogArgument / pow2z q11EdgeS000G012082F04LogK)) = q11EdgeS000G012082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F04LogUp_exact : rup (q11EdgeS000G012082F04LogArgument / pow2z q11EdgeS000G012082F04LogK) = q11EdgeS000G012082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogArgument = N3.frac (74538072199205947273136641650029349113898761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100018385543538906773310462088703617600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74538072199205947273136641650029349113898761 : Int) * 1 * (100018385543538906773310462088703617600000000 : Int) = (74538072199205947273136641650029349113898761 : Int) * 1562787274117795418332975970135994025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F04LogArgument / pow2z q11EdgeS000G012082F04LogK) = N3.frac (74538072199205947273136641650029349113898761) (100018385543538906773310462088703617600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100018385543538906773310462088703617600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819404119050 : Int)-1) * 100018385543538906773310462088703617600000000 < (74538072199205947273136641650029349113898761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27208282505499004724467888409238270379585535 rfl
  have hInt18 : (74538072199205947273136641650029349113898761 : Int) * 1099511627776 ≤ (819404119050 : Int) * 100018385543538906773310462088703617600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72810103038039902048842573679465347220414464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082F04LogArgument / pow2z q11EdgeS000G012082F04LogK)) = N3.frac (819404119050) 1099511627776 := root129_rup_cert (819404119050 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F04LogUp = N3.frac (409702059525) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819404119050 : Int) * 549755813888 = (409702059525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082F04LogArgument / pow2z q11EdgeS000G012082F04LogK)) = q11EdgeS000G012082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F04LogY_exact : logCoordinate q11EdgeS000G012082F04LogDown = q11EdgeS000G012082F04LogY := by
  have hBridge1 : q11EdgeS000G012082F04LogDown = N3.frac (819404119049) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819404119049 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280107508727 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082F04LogDown - (1 : Rat)) = N3.frac (-280107508727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819404119049 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918915746825 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082F04LogDown + (1 : Rat)) = N3.frac (1918915746825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280107508727 : Int) * 1099511627776 * (1918915746825 : Int) = (-280107508727 : Int) * 1099511627776 * (1918915746825 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082F04LogDown - (1 : Rat)) / (q11EdgeS000G012082F04LogDown + (1 : Rat))) = N3.frac (-280107508727) (1918915746825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082F04LogDown = ((q11EdgeS000G012082F04LogDown - (1 : Rat)) / (q11EdgeS000G012082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082F04LogDown = N3.frac (-280107508727) (1918915746825) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt23 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280107508727 : Int) * 1918915746825 = (-280107508727 : Int) * 1918915746825 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082F04LogDown = q11EdgeS000G012082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082F04LogH0 : Rat := ((2500022804742368971339038101350508437150935281693007198550935232469609703413830787546239274937412829809191699215598446998508 : Rat) / 2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625)
def q11EdgeS000G012082F04LogH1 : Rat := ((227614213454362677960811203905581451786056635565776011135641283107644880622750434498633031113153427 : Rat) / 674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625)
def q11EdgeS000G012082F04LogH2 : Rat := ((37179772244349989663812764022461021569419674085574383626956383591496245088 : Rat) / 183065653743429926213959179000033476440713572982854617174437418748291015625)
def q11EdgeS000G012082F04LogH3 : Rat := ((7222023100833991722847808368493463415225553949947 : Rat) / 49715871562746902661568138549203451064170709765625)
def q11EdgeS000G012082F04LogH4 : Rat := ((1526324297242579255697468 : Rat) / 13501538025847474157795625)
def q11EdgeS000G012082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F04LogP1 : Rat := ((78460216445246381160529 : Rat) / 3682237643412947497580625)
def q11EdgeS000G012082F04LogP2 : Rat := ((6156005564634910676391211965075073616867559841 : Rat) / 13558874062567337089518583240691850290228375390625)
def q11EdgeS000G012082F04LogP3 : Rat := ((483001529039396252868133573488301575819309775278183724148317934715889 : Rat) / 49926996475480888967443412454554584483830974449869441047573841476806640625)
def q11EdgeS000G012082F04LogP4 : Rat := ((37896404511815985409417720162406600008855858827886106109593991540254972295473170189715945281 : Rat) / 183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625)
def q11EdgeS000G012082F04LogP5 : Rat := ((2973360100493693735357373919539328457891120700910058895342477035811020661686996855070156202579561287744189041013649 : Rat) / 676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625)
def q11EdgeS000G012082F04LogP6 : Rat := ((233290477054394741745910367482216972282939295651535859632482986849258916477321543254193191086452604272456857882457977739658711419149060321 : Rat) / 2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625)
theorem q11EdgeS000G012082F04LogH6_exact : hsum (q11EdgeS000G012082F04LogY ^ 2) 6 0 = q11EdgeS000G012082F04LogH6 := by
  have hBridge1 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt2 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge6 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge8 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082F04LogH5_exact : hsum (q11EdgeS000G012082F04LogY ^ 2) 5 1 = q11EdgeS000G012082F04LogH5 := by
  have hBridge1 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt2 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge6 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge8 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78460216445246381160529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3682237643412947497580625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH6)) = q11EdgeS000G012082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 5 0 q11EdgeS000G012082F04LogH6 q11EdgeS000G012082F04LogH5 q11EdgeS000G012082F04LogH6_exact hBridge32
theorem q11EdgeS000G012082F04LogH4_exact : hsum (q11EdgeS000G012082F04LogY ^ 2) 4 2 = q11EdgeS000G012082F04LogH4 := by
  have hBridge1 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt2 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge6 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge8 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogH4 = N3.frac (1526324297242579255697468) (13501538025847474157795625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40504614077542422473386875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78460216445246381160529 : Int) * (1 : Int) * (40504614077542422473386875 : Int) = (78460216445246381160529 : Int) * 3682237643412947497580625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH5) = N3.frac (78460216445246381160529) (40504614077542422473386875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40504614077542422473386875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13501538025847474157795625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40504614077542422473386875 + (78460216445246381160529 : Int) * 9) * (13501538025847474157795625 : Int) = (1526324297242579255697468 : Int) * 9 * 40504614077542422473386875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH5)) = N3.frac (1526324297242579255697468) (13501538025847474157795625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13501538025847474157795625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13501538025847474157795625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1526324297242579255697468 : Int) * 13501538025847474157795625 = (1526324297242579255697468 : Int) * 13501538025847474157795625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH5)) = q11EdgeS000G012082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 4 1 q11EdgeS000G012082F04LogH5 q11EdgeS000G012082F04LogH4 q11EdgeS000G012082F04LogH5_exact hBridge32
theorem q11EdgeS000G012082F04LogH3_exact : hsum (q11EdgeS000G012082F04LogY ^ 2) 3 3 = q11EdgeS000G012082F04LogH3 := by
  have hBridge1 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt2 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge6 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge8 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogH3 = N3.frac (7222023100833991722847808368493463415225553949947) (49715871562746902661568138549203451064170709765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F04LogH4 = N3.frac (1526324297242579255697468) (13501538025847474157795625) := rfl
  have hInt19 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13501538025847474157795625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49715871562746902661568138549203451064170709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78460216445246381160529 : Int) * (1526324297242579255697468 : Int) * (49715871562746902661568138549203451064170709765625 : Int) = (119755734727291342623788575750113263201166840572 : Int) * 3682237643412947497580625 * 13501538025847474157795625 := rfl
  have hBridge23 : ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH4) = N3.frac (119755734727291342623788575750113263201166840572) (49715871562746902661568138549203451064170709765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49715871562746902661568138549203451064170709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49715871562746902661568138549203451064170709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49715871562746902661568138549203451064170709765625 + (119755734727291342623788575750113263201166840572 : Int) * 7) * (49715871562746902661568138549203451064170709765625 : Int) = (7222023100833991722847808368493463415225553949947 : Int) * 7 * 49715871562746902661568138549203451064170709765625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH4)) = N3.frac (7222023100833991722847808368493463415225553949947) (49715871562746902661568138549203451064170709765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49715871562746902661568138549203451064170709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49715871562746902661568138549203451064170709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7222023100833991722847808368493463415225553949947 : Int) * 49715871562746902661568138549203451064170709765625 = (7222023100833991722847808368493463415225553949947 : Int) * 49715871562746902661568138549203451064170709765625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH4)) = q11EdgeS000G012082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 3 2 q11EdgeS000G012082F04LogH4 q11EdgeS000G012082F04LogH3 q11EdgeS000G012082F04LogH4_exact hBridge32
theorem q11EdgeS000G012082F04LogH2_exact : hsum (q11EdgeS000G012082F04LogY ^ 2) 2 4 = q11EdgeS000G012082F04LogH2 := by
  have hBridge1 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt2 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge6 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge8 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogH2 = N3.frac (37179772244349989663812764022461021569419674085574383626956383591496245088) (183065653743429926213959179000033476440713572982854617174437418748291015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F04LogH3 = N3.frac (7222023100833991722847808368493463415225553949947) (49715871562746902661568138549203451064170709765625) := rfl
  have hInt19 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49715871562746902661568138549203451064170709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183065653743429926213959179000033476440713572982854617174437418748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78460216445246381160529 : Int) * (7222023100833991722847808368493463415225553949947 : Int) * (183065653743429926213959179000033476440713572982854617174437418748291015625 : Int) = (566641495664004421020928222454326281276959489003460192068899841838041963 : Int) * 3682237643412947497580625 * 49715871562746902661568138549203451064170709765625 := rfl
  have hBridge23 : ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH3) = N3.frac (566641495664004421020928222454326281276959489003460192068899841838041963) (183065653743429926213959179000033476440713572982854617174437418748291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183065653743429926213959179000033476440713572982854617174437418748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183065653743429926213959179000033476440713572982854617174437418748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183065653743429926213959179000033476440713572982854617174437418748291015625 + (566641495664004421020928222454326281276959489003460192068899841838041963 : Int) * 5) * (183065653743429926213959179000033476440713572982854617174437418748291015625 : Int) = (37179772244349989663812764022461021569419674085574383626956383591496245088 : Int) * 5 * 183065653743429926213959179000033476440713572982854617174437418748291015625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH3)) = N3.frac (37179772244349989663812764022461021569419674085574383626956383591496245088) (183065653743429926213959179000033476440713572982854617174437418748291015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183065653743429926213959179000033476440713572982854617174437418748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183065653743429926213959179000033476440713572982854617174437418748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37179772244349989663812764022461021569419674085574383626956383591496245088 : Int) * 183065653743429926213959179000033476440713572982854617174437418748291015625 = (37179772244349989663812764022461021569419674085574383626956383591496245088 : Int) * 183065653743429926213959179000033476440713572982854617174437418748291015625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH3)) = q11EdgeS000G012082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 2 3 q11EdgeS000G012082F04LogH3 q11EdgeS000G012082F04LogH2 q11EdgeS000G012082F04LogH3_exact hBridge32
theorem q11EdgeS000G012082F04LogH1_exact : hsum (q11EdgeS000G012082F04LogY ^ 2) 1 5 = q11EdgeS000G012082F04LogH1 := by
  have hBridge1 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt2 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge6 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge8 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogH1 = N3.frac (227614213454362677960811203905581451786056635565776011135641283107644880622750434498633031113153427) (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F04LogH2 = N3.frac (37179772244349989663812764022461021569419674085574383626956383591496245088) (183065653743429926213959179000033476440713572982854617174437418748291015625) := rfl
  have hInt19 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183065653743429926213959179000033476440713572982854617174437418748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78460216445246381160529 : Int) * (37179772244349989663812764022461021569419674085574383626956383591496245088 : Int) * (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 : Int) = (2917132977676664012790029102572619937267298386512464111756710756658805221006585810080327255731552 : Int) * 3682237643412947497580625 * 183065653743429926213959179000033476440713572982854617174437418748291015625 := rfl
  have hBridge23 : ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH2) = N3.frac (2917132977676664012790029102572619937267298386512464111756710756658805221006585810080327255731552) (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 + (2917132977676664012790029102572619937267298386512464111756710756658805221006585810080327255731552 : Int) * 3) * (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 : Int) = (227614213454362677960811203905581451786056635565776011135641283107644880622750434498633031113153427 : Int) * 3 * 674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH2)) = N3.frac (227614213454362677960811203905581451786056635565776011135641283107644880622750434498633031113153427) (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227614213454362677960811203905581451786056635565776011135641283107644880622750434498633031113153427 : Int) * 674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 = (227614213454362677960811203905581451786056635565776011135641283107644880622750434498633031113153427 : Int) * 674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH2)) = q11EdgeS000G012082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 1 4 q11EdgeS000G012082F04LogH2 q11EdgeS000G012082F04LogH1 q11EdgeS000G012082F04LogH2_exact hBridge32
theorem q11EdgeS000G012082F04LogH0_exact : hsum (q11EdgeS000G012082F04LogY ^ 2) 0 6 = q11EdgeS000G012082F04LogH0 := by
  have hBridge1 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt2 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge6 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge8 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F04LogH0 = N3.frac (2500022804742368971339038101350508437150935281693007198550935232469609703413830787546239274937412829809191699215598446998508) (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F04LogH1 = N3.frac (227614213454362677960811203905581451786056635565776011135641283107644880622750434498633031113153427) (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625) := rfl
  have hInt19 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78460216445246381160529 : Int) * (227614213454362677960811203905581451786056635565776011135641283107644880622750434498633031113153427 : Int) * (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 : Int) = (17858660453643806696398859688786999006311858274950856161782362436641407294423889671300381594056149373383258721061093482883 : Int) * 3682237643412947497580625 * 674091241430058041844063524409026495546368011537790641071653717052958226205231546065658111572265625 := rfl
  have hBridge23 : ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH1) = N3.frac (17858660453643806696398859688786999006311858274950856161782362436641407294423889671300381594056149373383258721061093482883) (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 + (17858660453643806696398859688786999006311858274950856161782362436641407294423889671300381594056149373383258721061093482883 : Int) * 1) * (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 : Int) = (2500022804742368971339038101350508437150935281693007198550935232469609703413830787546239274937412829809191699215598446998508 : Int) * 1 * 2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH1)) = N3.frac (2500022804742368971339038101350508437150935281693007198550935232469609703413830787546239274937412829809191699215598446998508) (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2500022804742368971339038101350508437150935281693007198550935232469609703413830787546239274937412829809191699215598446998508 : Int) * 2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 = (2500022804742368971339038101350508437150935281693007198550935232469609703413830787546239274937412829809191699215598446998508 : Int) * 2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F04LogY ^ 2) * q11EdgeS000G012082F04LogH1)) = q11EdgeS000G012082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 0 5 q11EdgeS000G012082F04LogH1 q11EdgeS000G012082F04LogH0 q11EdgeS000G012082F04LogH1_exact hBridge32
theorem q11EdgeS000G012082F04LogP0_exact : (q11EdgeS000G012082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F04LogP0 := by
  have hBridge1 : q11EdgeS000G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082F04LogP1_exact : (q11EdgeS000G012082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F04LogP1 := by
  have hBridge1 : q11EdgeS000G012082F04LogP1 = N3.frac (78460216445246381160529) (3682237643412947497580625) := rfl
  have hBridge2 : q11EdgeS000G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt4 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge8 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge10 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78460216445246381160529 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1 * 3682237643412947497580625 := rfl
  have hBridge15 : (q11EdgeS000G012082F04LogP0 * (q11EdgeS000G012082F04LogY ^ 2)) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78460216445246381160529 : Int) * 3682237643412947497580625 = (78460216445246381160529 : Int) * 3682237643412947497580625 := rfl
  have hBridge19 : (q11EdgeS000G012082F04LogP0 * (q11EdgeS000G012082F04LogY ^ 2)) = q11EdgeS000G012082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 0 q11EdgeS000G012082F04LogP0 q11EdgeS000G012082F04LogP1 q11EdgeS000G012082F04LogP0_exact hBridge19
theorem q11EdgeS000G012082F04LogP2_exact : (q11EdgeS000G012082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F04LogP2 := by
  have hBridge1 : q11EdgeS000G012082F04LogP2 = N3.frac (6156005564634910676391211965075073616867559841) (13558874062567337089518583240691850290228375390625) := rfl
  have hBridge2 : q11EdgeS000G012082F04LogP1 = N3.frac (78460216445246381160529) (3682237643412947497580625) := rfl
  have hBridge3 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt4 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge8 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge10 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge9.trans hBridge8
  have hInt11 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13558874062567337089518583240691850290228375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78460216445246381160529 : Int) * (78460216445246381160529 : Int) * (13558874062567337089518583240691850290228375390625 : Int) = (6156005564634910676391211965075073616867559841 : Int) * 3682237643412947497580625 * 3682237643412947497580625 := rfl
  have hBridge15 : (q11EdgeS000G012082F04LogP1 * (q11EdgeS000G012082F04LogY ^ 2)) = N3.frac (6156005564634910676391211965075073616867559841) (13558874062567337089518583240691850290228375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13558874062567337089518583240691850290228375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13558874062567337089518583240691850290228375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6156005564634910676391211965075073616867559841 : Int) * 13558874062567337089518583240691850290228375390625 = (6156005564634910676391211965075073616867559841 : Int) * 13558874062567337089518583240691850290228375390625 := rfl
  have hBridge19 : (q11EdgeS000G012082F04LogP1 * (q11EdgeS000G012082F04LogY ^ 2)) = q11EdgeS000G012082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 1 q11EdgeS000G012082F04LogP1 q11EdgeS000G012082F04LogP2 q11EdgeS000G012082F04LogP1_exact hBridge19
theorem q11EdgeS000G012082F04LogP3_exact : (q11EdgeS000G012082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F04LogP3 := by
  have hBridge1 : q11EdgeS000G012082F04LogP3 = N3.frac (483001529039396252868133573488301575819309775278183724148317934715889) (49926996475480888967443412454554584483830974449869441047573841476806640625) := rfl
  have hBridge2 : q11EdgeS000G012082F04LogP2 = N3.frac (6156005564634910676391211965075073616867559841) (13558874062567337089518583240691850290228375390625) := rfl
  have hBridge3 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt4 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge8 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge10 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge9.trans hBridge8
  have hInt11 : (13558874062567337089518583240691850290228375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49926996475480888967443412454554584483830974449869441047573841476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6156005564634910676391211965075073616867559841 : Int) * (78460216445246381160529 : Int) * (49926996475480888967443412454554584483830974449869441047573841476806640625 : Int) = (483001529039396252868133573488301575819309775278183724148317934715889 : Int) * 13558874062567337089518583240691850290228375390625 * 3682237643412947497580625 := rfl
  have hBridge15 : (q11EdgeS000G012082F04LogP2 * (q11EdgeS000G012082F04LogY ^ 2)) = N3.frac (483001529039396252868133573488301575819309775278183724148317934715889) (49926996475480888967443412454554584483830974449869441047573841476806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49926996475480888967443412454554584483830974449869441047573841476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49926996475480888967443412454554584483830974449869441047573841476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483001529039396252868133573488301575819309775278183724148317934715889 : Int) * 49926996475480888967443412454554584483830974449869441047573841476806640625 = (483001529039396252868133573488301575819309775278183724148317934715889 : Int) * 49926996475480888967443412454554584483830974449869441047573841476806640625 := rfl
  have hBridge19 : (q11EdgeS000G012082F04LogP2 * (q11EdgeS000G012082F04LogY ^ 2)) = q11EdgeS000G012082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 2 q11EdgeS000G012082F04LogP2 q11EdgeS000G012082F04LogP3 q11EdgeS000G012082F04LogP2_exact hBridge19
theorem q11EdgeS000G012082F04LogP4_exact : (q11EdgeS000G012082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F04LogP4 := by
  have hBridge1 : q11EdgeS000G012082F04LogP4 = N3.frac (37896404511815985409417720162406600008855858827886106109593991540254972295473170189715945281) (183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625) := rfl
  have hBridge2 : q11EdgeS000G012082F04LogP3 = N3.frac (483001529039396252868133573488301575819309775278183724148317934715889) (49926996475480888967443412454554584483830974449869441047573841476806640625) := rfl
  have hBridge3 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt4 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge8 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge10 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge9.trans hBridge8
  have hInt11 : (49926996475480888967443412454554584483830974449869441047573841476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483001529039396252868133573488301575819309775278183724148317934715889 : Int) * (78460216445246381160529 : Int) * (183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625 : Int) = (37896404511815985409417720162406600008855858827886106109593991540254972295473170189715945281 : Int) * 49926996475480888967443412454554584483830974449869441047573841476806640625 * 3682237643412947497580625 := rfl
  have hBridge15 : (q11EdgeS000G012082F04LogP3 * (q11EdgeS000G012082F04LogY ^ 2)) = N3.frac (37896404511815985409417720162406600008855858827886106109593991540254972295473170189715945281) (183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37896404511815985409417720162406600008855858827886106109593991540254972295473170189715945281 : Int) * 183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625 = (37896404511815985409417720162406600008855858827886106109593991540254972295473170189715945281 : Int) * 183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625 := rfl
  have hBridge19 : (q11EdgeS000G012082F04LogP3 * (q11EdgeS000G012082F04LogY ^ 2)) = q11EdgeS000G012082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 3 q11EdgeS000G012082F04LogP3 q11EdgeS000G012082F04LogP4 q11EdgeS000G012082F04LogP3_exact hBridge19
theorem q11EdgeS000G012082F04LogP5_exact : (q11EdgeS000G012082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F04LogP5 := by
  have hBridge1 : q11EdgeS000G012082F04LogP5 = N3.frac (2973360100493693735357373919539328457891120700910058895342477035811020661686996855070156202579561287744189041013649) (676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625) := rfl
  have hBridge2 : q11EdgeS000G012082F04LogP4 = N3.frac (37896404511815985409417720162406600008855858827886106109593991540254972295473170189715945281) (183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625) := rfl
  have hBridge3 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt4 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge8 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge10 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge9.trans hBridge8
  have hInt11 : (183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37896404511815985409417720162406600008855858827886106109593991540254972295473170189715945281 : Int) * (78460216445246381160529 : Int) * (676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625 : Int) = (2973360100493693735357373919539328457891120700910058895342477035811020661686996855070156202579561287744189041013649 : Int) * 183843065844561284139290052111552680603554912237579265746814650105352243510517694381543121337890625 * 3682237643412947497580625 := rfl
  have hBridge15 : (q11EdgeS000G012082F04LogP4 * (q11EdgeS000G012082F04LogY ^ 2)) = N3.frac (2973360100493693735357373919539328457891120700910058895342477035811020661686996855070156202579561287744189041013649) (676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2973360100493693735357373919539328457891120700910058895342477035811020661686996855070156202579561287744189041013649 : Int) * 676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625 = (2973360100493693735357373919539328457891120700910058895342477035811020661686996855070156202579561287744189041013649 : Int) * 676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625 := rfl
  have hBridge19 : (q11EdgeS000G012082F04LogP4 * (q11EdgeS000G012082F04LogY ^ 2)) = q11EdgeS000G012082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 4 q11EdgeS000G012082F04LogP4 q11EdgeS000G012082F04LogP5 q11EdgeS000G012082F04LogP4_exact hBridge19
theorem q11EdgeS000G012082F04LogP6_exact : (q11EdgeS000G012082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F04LogP6 := by
  have hBridge1 : q11EdgeS000G012082F04LogP6 = N3.frac (233290477054394741745910367482216972282939295651535859632482986849258916477321543254193191086452604272456857882457977739658711419149060321) (2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625) := rfl
  have hBridge2 : q11EdgeS000G012082F04LogP5 = N3.frac (2973360100493693735357373919539328457891120700910058895342477035811020661686996855070156202579561287744189041013649) (676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625) := rfl
  have hBridge3 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hInt4 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge8 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge10 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge9.trans hBridge8
  have hInt11 : (676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2973360100493693735357373919539328457891120700910058895342477035811020661686996855070156202579561287744189041013649 : Int) * (78460216445246381160529 : Int) * (2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625 : Int) = (233290477054394741745910367482216972282939295651535859632482986849258916477321543254193191086452604272456857882457977739658711419149060321 : Int) * 676953857533288681266174338635014937675806388204924457015223510008991353487110972147710607275460912846129574680328369140625 * 3682237643412947497580625 := rfl
  have hBridge15 : (q11EdgeS000G012082F04LogP5 * (q11EdgeS000G012082F04LogY ^ 2)) = N3.frac (233290477054394741745910367482216972282939295651535859632482986849258916477321543254193191086452604272456857882457977739658711419149060321) (2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233290477054394741745910367482216972282939295651535859632482986849258916477321543254193191086452604272456857882457977739658711419149060321 : Int) * 2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625 = (233290477054394741745910367482216972282939295651535859632482986849258916477321543254193191086452604272456857882457977739658711419149060321 : Int) * 2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625 := rfl
  have hBridge19 : (q11EdgeS000G012082F04LogP5 * (q11EdgeS000G012082F04LogY ^ 2)) = q11EdgeS000G012082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04LogY ^ 2) 5 q11EdgeS000G012082F04LogP5 q11EdgeS000G012082F04LogP6 q11EdgeS000G012082F04LogP5_exact hBridge19
def q11EdgeS000G012082F04LogPositive : QI := ⟨((2124717759409 : Rat) / 549755813888), ((2124717759441 : Rat) / 549755813888)⟩
theorem q11EdgeS000G012082F04LogPositive_exact : logPos q11EdgeS000G012082F04LogArgument q11EdgeS000G012082F04LogK = q11EdgeS000G012082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082F04LogArgument q11EdgeS000G012082F04LogK q11EdgeS000G012082F04LogDown q11EdgeS000G012082F04LogUp q11EdgeS000G012082F04LogY q11EdgeS000G012082F04LogH0 q11EdgeS000G012082F04LogP6 q11EdgeS000G012082F04LogPositive
    q11EdgeS000G012082F04LogDown_exact q11EdgeS000G012082F04LogUp_exact q11EdgeS000G012082F04LogY_exact q11EdgeS000G012082F04LogH0_exact q11EdgeS000G012082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F04LogDown = N3.frac (819404119049) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082F04LogUp = N3.frac (409702059525) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G012082F04LogY = N3.frac (-280107508727) (1918915746825) := rfl
  have hBridge7 : q11EdgeS000G012082F04LogH0 = N3.frac (2500022804742368971339038101350508437150935281693007198550935232469609703413830787546239274937412829809191699215598446998508) (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625) := rfl
  have hBridge8 : q11EdgeS000G012082F04LogP6 = N3.frac (233290477054394741745910367482216972282939295651535859632482986849258916477321543254193191086452604272456857882457977739658711419149060321) (2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819404119049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819404119048 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918915746825 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918915746824 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280107508727 : Int) * 1 < (0 : Int) * 1918915746825 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280107508726 rfl
  have hBridge16 : q11EdgeS000G012082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082F04LogY) = N3.frac (280107508727) (1918915746825) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280107508727) (1918915746825))
  have hInt18 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280107508727 : Int) * (2500022804742368971339038101350508437150935281693007198550935232469609703413830787546239274937412829809191699215598446998508 : Int) * (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 : Int) = (-700275159597072133626003627849823052545142735433036217202979912382992973761273489015109500620561516604579929632849201047162226565979316 : Int) * 1918915746825 * 2482164144288725164642639241661721438144623423418056342389152870032968296119406897874938893343356680435808440494537353515625 := rfl
  have hBridge22 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0) = N3.frac (-700275159597072133626003627849823052545142735433036217202979912382992973761273489015109500620561516604579929632849201047162226565979316) (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-700275159597072133626003627849823052545142735433036217202979912382992973761273489015109500620561516604579929632849201047162226565979316 : Int) * (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 : Int) = (-1400550319194144267252007255699646105090285470866072434405959824765985947522546978030219001241123033209159859265698402094324453131958632 : Int) * 1 * 4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) = N3.frac (-1400550319194144267252007255699646105090285470866072434405959824765985947522546978030219001241123033209159859265698402094324453131958632) (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4783290832674629215478260555991813578656957489553770310638556810822632160388193204830456391543919676903846788001001971569816209536594589377094805240631103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280107508727 : Int) * (233290477054394741745910367482216972282939295651535859632482986849258916477321543254193191086452604272456857882457977739658711419149060321 : Int) * (4783290832674629215478260555991813578656957489553770310638556810822632160388193204830456391543919676903846788001001971569816209536594589377094805240631103515625 : Int) = (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367 : Int) * 1918915746825 * 2492704977062681109190058540960044465842285503468834827246640394363700132479990914376739856708179461215176631573943658973609095020353794097900390625 := rfl
  have hBridge32 : ((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) = N3.frac (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367) (4783290832674629215478260555991813578656957489553770310638556810822632160388193204830456391543919676903846788001001971569816209536594589377094805240631103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918915746825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280107508727 : Int) * (-280107508727 : Int) * (3682237643412947497580625 : Int) = (78460216445246381160529 : Int) * 1918915746825 * 1918915746825 := rfl
  have hBridge37 : (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) = N3.frac (78460216445246381160529) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082F04LogY ^ 2) = (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogY) := pow_two q11EdgeS000G012082F04LogY
  have hBridge39 : (q11EdgeS000G012082F04LogY ^ 2) = N3.frac (78460216445246381160529) (3682237643412947497580625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3682237643412947497580625 - (78460216445246381160529 : Int) * 1) * (3682237643412947497580625 : Int) = (3603777426967701116420096 : Int) * 1 * 3682237643412947497580625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2)) = N3.frac (3603777426967701116420096) (3682237643412947497580625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4783290832674629215478260555991813578656957489553770310638556810822632160388193204830456391543919676903846788001001971569816209536594589377094805240631103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3682237643412947497580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4681369644963245510024900733249401924740146230248175474932603802366071567363139966668579053363179792159394268020812435575085162994314772480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603777426967701116420096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367 : Int) * 3682237643412947497580625 * (4681369644963245510024900733249401924740146230248175474932603802366071567363139966668579053363179792159394268020812435575085162994314772480000000000000000000000 : Int) = (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367 : Int) * 4783290832674629215478260555991813578656957489553770310638556810822632160388193204830456391543919676903846788001001971569816209536594589377094805240631103515625 * (3603777426967701116420096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))) = N3.frac (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367) (4681369644963245510024900733249401924740146230248175474932603802366071567363139966668579053363179792159394268020812435575085162994314772480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4681369644963245510024900733249401924740146230248175474932603802366071567363139966668579053363179792159394268020812435575085162994314772480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367 : Int) * (2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000 : Int) = (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367 : Int) * 1 * 4681369644963245510024900733249401924740146230248175474932603802366071567363139966668579053363179792159394268020812435575085162994314772480000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2)))) = N3.frac (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367) (2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G012082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G012082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G012082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409702059525 : Int) * 1099511627776 - (819404119049 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G012082F04LogUp - q11EdgeS000G012082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819404119049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819404119049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819404119049 : Int) = (1 : Int) * 1099511627776 * (819404119049 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082F04LogUp - q11EdgeS000G012082F04LogDown) / q11EdgeS000G012082F04LogDown) = N3.frac (1) (819404119049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1400550319194144267252007255699646105090285470866072434405959824765985947522546978030219001241123033209159859265698402094324453131958632 : Int) * 2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000 - (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367 : Int) * 4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625) * (5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 : Int) = (-1514181487837041830301404715306714311164188291256588129755659215547014258112344369273218286480768102296256002154660205946487140242106352430913300205859366867609 : Int) * 4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 * 2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) = N3.frac (-1514181487837041830301404715306714311164188291256588129755659215547014258112344369273218286480768102296256002154660205946487140242106352430913300205859366867609) (5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1514181487837041830301404715306714311164188291256588129755659215547014258112344369273218286480768102296256002154660205946487140242106352430913300205859366867609 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000) * (5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 : Int) = (19902014437893184471252331548545501390845869185639014258409056778528891888247311315314939990544881310773654007689734821172392102150763378907571761056310505663847 : Int) * 5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) + ((q11EdgeS000G012082F04LogK : Rat) * L2.lo)) = N3.frac (19902014437893184471252331548545501390845869185639014258409056778528891888247311315314939990544881310773654007689734821172392102150763378907571761056310505663847) (5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1400550319194144267252007255699646105090285470866072434405959824765985947522546978030219001241123033209159859265698402094324453131958632 : Int) * 2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000 + (65346414337439868377295499476084867581050935869923813952959175251557818180653908274659027251592501462719086805041596739922224242840869968778356921367 : Int) * 4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625) * (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Int) = (-7570907437747588036083346472233070567347074369499820059639972170769969435027449846391705450361341911946244978593481120021520572932242828812067361716172982067971 : Int) * 4763063862680036107737401164652353847492403098906647780445609184378405520319519436811744871971206305590832220064213718054294586181640625 * 2340684822481622755012450366624700962370073115124087737466301901183035783681569983334289526681589896079697134010406217787542581497157386240000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) = N3.frac (-7570907437747588036083346472233070567347074369499820059639972170769969435027449846391705450361341911946244978593481120021520572932242828812067361716172982067971) (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819404119049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7570907437747588036083346472233070567347074369499820059639972170769969435027449846391705450361341911946244978593481120021520572932242828812067361716172982067971 : Int) * 819404119049 + (1 : Int) * 25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000) * (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Int) = (-7570907437716165771478208260401009735769657402867782208117535400608297939725762828205365816003772197667109688016306172679288704097942269452067361716172982067971 : Int) * 25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 * 819404119049 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) + ((q11EdgeS000G012082F04LogUp - q11EdgeS000G012082F04LogDown) / q11EdgeS000G012082F04LogDown)) = N3.frac (-7570907437716165771478208260401009735769657402867782208117535400608297939725762828205365816003772197667109688016306172679288704097942269452067361716172982067971) (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7570907437716165771478208260401009735769657402867782208117535400608297939725762828205365816003772197667109688016306172679288704097942269452067361716172982067971 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000) * (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Int) = (99510072190934965736444958257143855876111451705807459996222469395369422582745291520213505930847458486582503469966653896056367518711093197614335754973488768081149 : Int) * 25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) + ((q11EdgeS000G012082F04LogUp - q11EdgeS000G012082F04LogDown) / q11EdgeS000G012082F04LogDown)) + ((q11EdgeS000G012082F04LogK : Rat) * L2.hi)) = N3.frac (99510072190934965736444958257143855876111451705807459996222469395369422582745291520213505930847458486582503469966653896056367518711093197614335754973488768081149) (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249435518818 : Int) * 5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 ≤ (19902014437893184471252331548545501390845869185639014258409056778528891888247311315314939990544881310773654007689734821172392102150763378907571761056310505663847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3840705125746563932420019300027419482885412355469442880891093192190115440524364739828148533084955022766272384179067163904214767928620269050889279346082444214272 rfl
  have hInt115 : (19902014437893184471252331548545501390845869185639014258409056778528891888247311315314939990544881310773654007689734821172392102150763378907571761056310505663847 : Int) * 1099511627776 < ((4249435518818 : Int)+1) * 5149506609459570061027390806574342117214160853272993022425864182602678724099453963335436958699497771375333694822893679132593679293746249728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1308801483713006128607371506546922634328748497803550141534770990412563283575089223507288425614542748609061310643826515228378911365125980677110720653917555785727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) + ((q11EdgeS000G012082F04LogK : Rat) * L2.lo))) = N3.frac (4249435518818) 1099511627776 := root129_rdn_cert (4249435518818 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249435518882 : Int)-1) * 25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 < (99510072190934965736444958257143855876111451705807459996222469395369422582745291520213505930847458486582503469966653896056367518711093197614335754973488768081149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12339221867866220296569950114596119601178155909846975163741355790978569514129002855594776442692603262973429779407239702920717521121720252058523118557089050394623 rfl
  have hInt119 : (99510072190934965736444958257143855876111451705807459996222469395369422582745291520213505930847458486582503469966653896056367518711093197614335754973488768081149 : Int) * 1099511627776 ≤ (4249435518882 : Int) * 25747533047297850305136954032871710586070804266364965112129320913013393620497269816677184793497488856876668474114468395662968396468731248640000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13408311179431630008567003918275590984892648356517989948387965122034824106368266961082408350804885593903238694707228692742250875347010996581476881442910949605376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) + ((q11EdgeS000G012082F04LogUp - q11EdgeS000G012082F04LogDown) / q11EdgeS000G012082F04LogDown)) + ((q11EdgeS000G012082F04LogK : Rat) * L2.hi))) = N3.frac (4249435518882) 1099511627776 := root129_rup_cert (4249435518882 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082F04LogPositive.lo = N3.frac (2124717759409) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G012082F04LogPositive.hi = N3.frac (2124717759441) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249435518818 : Int) * 549755813888 = (2124717759409 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) + ((q11EdgeS000G012082F04LogK : Rat) * L2.lo))) = q11EdgeS000G012082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249435518882 : Int) * 549755813888 = (2124717759441 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082F04LogY * q11EdgeS000G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F04LogY) * q11EdgeS000G012082F04LogP6) / ((1 : Rat) - (q11EdgeS000G012082F04LogY ^ 2))))) + ((q11EdgeS000G012082F04LogUp - q11EdgeS000G012082F04LogDown) / q11EdgeS000G012082F04LogDown)) + ((q11EdgeS000G012082F04LogK : Rat) * L2.hi))) = q11EdgeS000G012082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082F04LogValue : QI := ⟨((2124717759409 : Rat) / 549755813888), ((2124717759441 : Rat) / 549755813888)⟩
theorem q11EdgeS000G012082F04LogValue_exact : logI q11EdgeS000G012082F04LogArgument = q11EdgeS000G012082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082F04LogArgument q11EdgeS000G012082F04LogK q11EdgeS000G012082F04LogPositive q11EdgeS000G012082F04LogValue q11EdgeS000G012082F04LogK_exact q11EdgeS000G012082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F04LogArgument = N3.frac (74538072199205947273136641650029349113898761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (74538072199205947273136641650029349113898761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74538072199205947273136641650029349113898760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F04LogPositive.lo = N3.frac (2124717759409) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G012082F04LogPositive.hi = N3.frac (2124717759441) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G012082F04LogValue.lo = N3.frac (2124717759409) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G012082F04LogValue.hi = N3.frac (2124717759441) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124717759409 : Int) * 549755813888 = (2124717759409 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G012082F04LogPositive.lo = q11EdgeS000G012082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124717759441 : Int) * 549755813888 = (2124717759441 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G012082F04LogPositive.hi = q11EdgeS000G012082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082F04AtanMagnitude : Rat := ((89005152690833481373 : Rat) / 282935225000000000)
def q11EdgeS000G012082F04AtanReduced : Rat := ((282935225000000000 : Rat) / 89005152690833481373)
def q11EdgeS000G012082F04AtanRatio : Rat := ((282935225000000000 : Rat) / 89005152690833481373)
def q11EdgeS000G012082F04AtanDown : Rat := ((436899663 : Rat) / 137438953472)
def q11EdgeS000G012082F04AtanUp : Rat := ((3495197305 : Rat) / 1099511627776)
def q11EdgeS000G012082F04AtanIndex : Nat := 0
theorem q11EdgeS000G012082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082F04AtanArgument = q11EdgeS000G012082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082F04AtanArgument = N3.frac (89005152690833481373) (282935225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (282935225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282935224999999999 rfl
  have hInt5 : (0 : Int) * 282935225000000000 ≤ (89005152690833481373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89005152690833481373 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082F04AtanMagnitude = N3.frac (89005152690833481373) (282935225000000000) := rfl
  have hInt8 : (282935225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (282935225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89005152690833481373 : Int) * 282935225000000000 = (89005152690833481373 : Int) * 282935225000000000 := rfl
  have hBridge11 : q11EdgeS000G012082F04AtanArgument = q11EdgeS000G012082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082F04AtanMagnitude = q11EdgeS000G012082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G012082F04AtanMagnitude = N3.frac (89005152690833481373) (282935225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (282935225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282935224999999999 rfl
  have hInt5 : (1 : Int) * 282935225000000000 < (89005152690833481373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88722217465833481372 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (282935225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 282935225000000000 * (89005152690833481373 : Int) = (282935225000000000 : Int) * 1 * (89005152690833481373 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082F04AtanMagnitude) = N3.frac (282935225000000000) (89005152690833481373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082F04AtanReduced = N3.frac (282935225000000000) (89005152690833481373) := rfl
  have hInt14 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (282935225000000000 : Int) * 89005152690833481373 = (282935225000000000 : Int) * 89005152690833481373 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082F04AtanMagnitude) = q11EdgeS000G012082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082F04AtanIndex_exact : atIdx q11EdgeS000G012082F04AtanReduced = q11EdgeS000G012082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G012082F04AtanReduced = N3.frac (282935225000000000) (89005152690833481373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (89005152690833481373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89005152690833481372 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (282935225000000000 : Int) * 8 < (1 : Int) * 89005152690833481373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86741670890833481372 rfl
  have hBridge13 : q11EdgeS000G012082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082F04AtanIndex]
theorem q11EdgeS000G012082F04AtanRatio_exact : (q11EdgeS000G012082F04AtanReduced - (q11EdgeS000G012082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082F04AtanReduced * ((q11EdgeS000G012082F04AtanIndex : Rat) / 4)) = q11EdgeS000G012082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G012082F04AtanReduced = N3.frac (282935225000000000) (89005152690833481373) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((282935225000000000 : Int) * 1 - (0 : Int) * 89005152690833481373) * (89005152690833481373 : Int) = (282935225000000000 : Int) * 89005152690833481373 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082F04AtanReduced - ((q11EdgeS000G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (282935225000000000) (89005152690833481373) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282935225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89005152690833481373 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082F04AtanReduced * ((q11EdgeS000G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082F04AtanReduced * ((q11EdgeS000G012082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (282935225000000000 : Int) * 1 * (89005152690833481373 : Int) = (282935225000000000 : Int) * 89005152690833481373 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F04AtanReduced - ((q11EdgeS000G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F04AtanReduced * ((q11EdgeS000G012082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (282935225000000000) (89005152690833481373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082F04AtanRatio = N3.frac (282935225000000000) (89005152690833481373) := rfl
  have hInt35 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (89005152690833481373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (282935225000000000 : Int) * 89005152690833481373 = (282935225000000000 : Int) * 89005152690833481373 := rfl
  have hBridge38 : ((q11EdgeS000G012082F04AtanReduced - ((q11EdgeS000G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F04AtanReduced * ((q11EdgeS000G012082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082F04AtanDown_exact : rdn q11EdgeS000G012082F04AtanRatio = q11EdgeS000G012082F04AtanDown := by
  have hBridge1 : q11EdgeS000G012082F04AtanRatio = N3.frac (282935225000000000) (89005152690833481373) := rfl
  have hInt2 : 0 < (89005152690833481373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3495197304 : Int) * 89005152690833481373 ≤ (282935225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67809279992156181608 rfl
  have hInt4 : (282935225000000000 : Int) * 1099511627776 < ((3495197304 : Int)+1) * 89005152690833481373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21195872698677299764 rfl
  have hBridge5 : (rdn q11EdgeS000G012082F04AtanRatio) = N3.frac (3495197304) 1099511627776 := root129_rdn_cert (3495197304 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3495197304 : Int) * 137438953472 = (436899663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082F04AtanRatio) = q11EdgeS000G012082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082F04AtanUp_exact : rup q11EdgeS000G012082F04AtanRatio = q11EdgeS000G012082F04AtanUp := by
  have hBridge1 : q11EdgeS000G012082F04AtanRatio = N3.frac (282935225000000000) (89005152690833481373) := rfl
  have hInt2 : 0 < (89005152690833481373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3495197305 : Int)-1) * 89005152690833481373 < (282935225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67809279992156181607 rfl
  have hInt4 : (282935225000000000 : Int) * 1099511627776 ≤ (3495197305 : Int) * 89005152690833481373 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21195872698677299765 rfl
  have hBridge5 : (rup q11EdgeS000G012082F04AtanRatio) = N3.frac (3495197305) 1099511627776 := root129_rup_cert (3495197305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F04AtanUp = N3.frac (3495197305) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3495197305 : Int) * 1099511627776 = (3495197305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082F04AtanRatio) = q11EdgeS000G012082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082F04AtanH0 : Rat := ((925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G012082F04AtanH1 : Rat := ((49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G012082F04AtanH2 : Rat := ((518975227391980308452626620921914835025269021990967135335922700855933 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G012082F04AtanH3 : Rat := ((3924900306890860287781053468474773115062218055 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G012082F04AtanH4 : Rat := ((207782407314424623780503 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G012082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F04AtanP1 : Rat := ((190881315529513569 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G012082F04AtanP2 : Rat := ((36435676618277718002511089755117761 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G012082F04AtanP3 : Rat := ((6954889885104789012592575207225104297847456642399009 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G012082F04AtanP4 : Rat := ((1327558530631709604585059083841405850263953756457053376906290977653121 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G012082F04AtanP5 : Rat := ((253406118769408765632518484571756199707809631882457835241594582416215664463718344698849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G012082F04AtanP6 : Rat := ((48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G012082F04AtanH6_exact : hsum (-q11EdgeS000G012082F04AtanDown ^ 2) 6 0 = q11EdgeS000G012082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge8 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (-190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082F04AtanH5_exact : hsum (-q11EdgeS000G012082F04AtanDown ^ 2) 5 1 = q11EdgeS000G012082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge8 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (-190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-190881315529513569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH6)) = q11EdgeS000G012082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F04AtanDown ^ 2) 5 0 q11EdgeS000G012082F04AtanH6 q11EdgeS000G012082F04AtanH5 q11EdgeS000G012082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_510a730781033f44 : q11EdgeS000G012082F04AtanH4 = N3.frac (207782407314424623780503) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanH4_exact : hsum (-q11EdgeS000G012082F04AtanDown ^ 2) 4 2 = q11EdgeS000G012082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge8 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (-190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F04AtanH4 = N3.frac (207782407314424623780503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_510a730781033f44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-190881315529513569 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-190881315529513569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH5) = N3.frac (-190881315529513569) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-190881315529513569 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207782407314424623780503 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH5)) = N3.frac (207782407314424623780503) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207782407314424623780503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207782407314424623780503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH5)) = q11EdgeS000G012082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F04AtanDown ^ 2) 4 1 q11EdgeS000G012082F04AtanH5 q11EdgeS000G012082F04AtanH4 q11EdgeS000G012082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_98364bd6c9c5e334 : q11EdgeS000G012082F04AtanH3 = N3.frac (3924900306890860287781053468474773115062218055) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanH3_exact : hsum (-q11EdgeS000G012082F04AtanDown ^ 2) 3 3 = q11EdgeS000G012082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge8 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (-190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F04AtanH3 = N3.frac (3924900306890860287781053468474773115062218055) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_98364bd6c9c5e334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F04AtanH4 = N3.frac (207782407314424623780503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_510a730781033f44
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-190881315529513569 : Int) * (207782407314424623780503 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-4406864361340732747563930191215712905023 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH4) = N3.frac (-4406864361340732747563930191215712905023) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-4406864361340732747563930191215712905023 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924900306890860287781053468474773115062218055 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH4)) = N3.frac (3924900306890860287781053468474773115062218055) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924900306890860287781053468474773115062218055 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924900306890860287781053468474773115062218055 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH4)) = q11EdgeS000G012082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F04AtanDown ^ 2) 3 2 q11EdgeS000G012082F04AtanH4 q11EdgeS000G012082F04AtanH3 q11EdgeS000G012082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2457bb6295ce213a : q11EdgeS000G012082F04AtanH2 = N3.frac (518975227391980308452626620921914835025269021990967135335922700855933) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanH2_exact : hsum (-q11EdgeS000G012082F04AtanDown ^ 2) 2 4 = q11EdgeS000G012082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge8 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (-190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F04AtanH2 = N3.frac (518975227391980308452626620921914835025269021990967135335922700855933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2457bb6295ce213a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F04AtanH3 = N3.frac (3924900306890860287781053468474773115062218055) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_98364bd6c9c5e334
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-190881315529513569 : Int) * (3924900306890860287781053468474773115062218055 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-749190133901518942683900642611088449201628587776985064359288295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH3) = N3.frac (-749190133901518942683900642611088449201628587776985064359288295) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-749190133901518942683900642611088449201628587776985064359288295 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518975227391980308452626620921914835025269021990967135335922700855933 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH3)) = N3.frac (518975227391980308452626620921914835025269021990967135335922700855933) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518975227391980308452626620921914835025269021990967135335922700855933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518975227391980308452626620921914835025269021990967135335922700855933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH3)) = q11EdgeS000G012082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F04AtanDown ^ 2) 2 3 q11EdgeS000G012082F04AtanH3 q11EdgeS000G012082F04AtanH2 q11EdgeS000G012082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d6d834fd6263482 : q11EdgeS000G012082F04AtanH1 = N3.frac (49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanH1_exact : hsum (-q11EdgeS000G012082F04AtanDown ^ 2) 1 5 = q11EdgeS000G012082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge8 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (-190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F04AtanH1 = N3.frac (49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4d6d834fd6263482
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F04AtanH2 = N3.frac (518975227391980308452626620921914835025269021990967135335922700855933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2457bb6295ce213a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-190881315529513569 : Int) * (518975227391980308452626620921914835025269021990967135335922700855933 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-99062674131809646610457039712052805496404603754676129934280385471162559830239437654877 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH2) = N3.frac (-99062674131809646610457039712052805496404603754676129934280385471162559830239437654877) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-99062674131809646610457039712052805496404603754676129934280385471162559830239437654877 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH2)) = N3.frac (49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH2)) = q11EdgeS000G012082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F04AtanDown ^ 2) 1 4 q11EdgeS000G012082F04AtanH2 q11EdgeS000G012082F04AtanH1 q11EdgeS000G012082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_741e341401218e0d : q11EdgeS000G012082F04AtanH0 = N3.frac (925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanH0_exact : hsum (-q11EdgeS000G012082F04AtanDown ^ 2) 0 6 = q11EdgeS000G012082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge8 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (-190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F04AtanH0 = N3.frac (925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_741e341401218e0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F04AtanH1 = N3.frac (49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4d6d834fd6263482
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-190881315529513569 : Int) * (49015880992526176021894643006231525841884469008775327002542326721433386537875798774225034729 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-3118738615230491911004172013253560469121978003774585276102267796001701001027763692708876874219303994500579267 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH1) = N3.frac (-3118738615230491911004172013253560469121978003774585276102267796001701001027763692708876874219303994500579267) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-3118738615230491911004172013253560469121978003774585276102267796001701001027763692708876874219303994500579267 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH1)) = N3.frac (925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F04AtanDown ^ 2)) * q11EdgeS000G012082F04AtanH1)) = q11EdgeS000G012082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F04AtanDown ^ 2) 0 5 q11EdgeS000G012082F04AtanH1 q11EdgeS000G012082F04AtanH0 q11EdgeS000G012082F04AtanH1_exact hBridge33
theorem q11EdgeS000G012082F04AtanP0_exact : (q11EdgeS000G012082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2ee5f69f4de740b1 : q11EdgeS000G012082F04AtanP1 = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanP1_exact : (q11EdgeS000G012082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G012082F04AtanP1 = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2ee5f69f4de740b1
  have hBridge2 : q11EdgeS000G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge10 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (190881315529513569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F04AtanP0 * (q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190881315529513569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (190881315529513569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F04AtanP0 * (q11EdgeS000G012082F04AtanDown ^ 2)) = q11EdgeS000G012082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04AtanDown ^ 2) 0 q11EdgeS000G012082F04AtanP0 q11EdgeS000G012082F04AtanP1 q11EdgeS000G012082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3c4e5e55bfb759b : q11EdgeS000G012082F04AtanP2 = N3.frac (36435676618277718002511089755117761) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanP2_exact : (q11EdgeS000G012082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G012082F04AtanP2 = N3.frac (36435676618277718002511089755117761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f3c4e5e55bfb759b
  have hBridge2 : q11EdgeS000G012082F04AtanP1 = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2ee5f69f4de740b1
  have hBridge3 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge10 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190881315529513569 : Int) * (190881315529513569 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (36435676618277718002511089755117761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F04AtanP1 * (q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (36435676618277718002511089755117761) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36435676618277718002511089755117761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (36435676618277718002511089755117761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F04AtanP1 * (q11EdgeS000G012082F04AtanDown ^ 2)) = q11EdgeS000G012082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04AtanDown ^ 2) 1 q11EdgeS000G012082F04AtanP1 q11EdgeS000G012082F04AtanP2 q11EdgeS000G012082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0decf59c932a6742 : q11EdgeS000G012082F04AtanP3 = N3.frac (6954889885104789012592575207225104297847456642399009) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanP3_exact : (q11EdgeS000G012082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G012082F04AtanP3 = N3.frac (6954889885104789012592575207225104297847456642399009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0decf59c932a6742
  have hBridge2 : q11EdgeS000G012082F04AtanP2 = N3.frac (36435676618277718002511089755117761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f3c4e5e55bfb759b
  have hBridge3 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge10 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36435676618277718002511089755117761 : Int) * (190881315529513569 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6954889885104789012592575207225104297847456642399009 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F04AtanP2 * (q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (6954889885104789012592575207225104297847456642399009) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6954889885104789012592575207225104297847456642399009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6954889885104789012592575207225104297847456642399009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F04AtanP2 * (q11EdgeS000G012082F04AtanDown ^ 2)) = q11EdgeS000G012082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04AtanDown ^ 2) 2 q11EdgeS000G012082F04AtanP2 q11EdgeS000G012082F04AtanP3 q11EdgeS000G012082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0f26a048271cf0ec : q11EdgeS000G012082F04AtanP4 = N3.frac (1327558530631709604585059083841405850263953756457053376906290977653121) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanP4_exact : (q11EdgeS000G012082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G012082F04AtanP4 = N3.frac (1327558530631709604585059083841405850263953756457053376906290977653121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0f26a048271cf0ec
  have hBridge2 : q11EdgeS000G012082F04AtanP3 = N3.frac (6954889885104789012592575207225104297847456642399009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0decf59c932a6742
  have hBridge3 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge10 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6954889885104789012592575207225104297847456642399009 : Int) * (190881315529513569 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1327558530631709604585059083841405850263953756457053376906290977653121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F04AtanP3 * (q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (1327558530631709604585059083841405850263953756457053376906290977653121) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1327558530631709604585059083841405850263953756457053376906290977653121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1327558530631709604585059083841405850263953756457053376906290977653121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F04AtanP3 * (q11EdgeS000G012082F04AtanDown ^ 2)) = q11EdgeS000G012082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04AtanDown ^ 2) 3 q11EdgeS000G012082F04AtanP3 q11EdgeS000G012082F04AtanP4 q11EdgeS000G012082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ca23bf65a0a99d2 : q11EdgeS000G012082F04AtanP5 = N3.frac (253406118769408765632518484571756199707809631882457835241594582416215664463718344698849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanP5_exact : (q11EdgeS000G012082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G012082F04AtanP5 = N3.frac (253406118769408765632518484571756199707809631882457835241594582416215664463718344698849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4ca23bf65a0a99d2
  have hBridge2 : q11EdgeS000G012082F04AtanP4 = N3.frac (1327558530631709604585059083841405850263953756457053376906290977653121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0f26a048271cf0ec
  have hBridge3 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge10 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1327558530631709604585059083841405850263953756457053376906290977653121 : Int) * (190881315529513569 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (253406118769408765632518484571756199707809631882457835241594582416215664463718344698849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F04AtanP4 * (q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (253406118769408765632518484571756199707809631882457835241594582416215664463718344698849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253406118769408765632518484571756199707809631882457835241594582416215664463718344698849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (253406118769408765632518484571756199707809631882457835241594582416215664463718344698849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F04AtanP4 * (q11EdgeS000G012082F04AtanDown ^ 2)) = q11EdgeS000G012082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04AtanDown ^ 2) 4 q11EdgeS000G012082F04AtanP4 q11EdgeS000G012082F04AtanP5 q11EdgeS000G012082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc614e1993213af3 : q11EdgeS000G012082F04AtanP6 = N3.frac (48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanP6_exact : (q11EdgeS000G012082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G012082F04AtanP6 = N3.frac (48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bc614e1993213af3
  have hBridge2 : q11EdgeS000G012082F04AtanP5 = N3.frac (253406118769408765632518484571756199707809631882457835241594582416215664463718344698849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4ca23bf65a0a99d2
  have hBridge3 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (436899663 : Int) * (436899663 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190881315529513569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F04AtanDown ^ 2) = (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanDown) := pow_two q11EdgeS000G012082F04AtanDown
  have hBridge10 : (q11EdgeS000G012082F04AtanDown ^ 2) = N3.frac (190881315529513569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253406118769408765632518484571756199707809631882457835241594582416215664463718344698849 : Int) * (190881315529513569 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F04AtanP5 * (q11EdgeS000G012082F04AtanDown ^ 2)) = N3.frac (48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F04AtanP5 * (q11EdgeS000G012082F04AtanDown ^ 2)) = q11EdgeS000G012082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F04AtanDown ^ 2) 5 q11EdgeS000G012082F04AtanP5 q11EdgeS000G012082F04AtanP6 q11EdgeS000G012082F04AtanP5_exact hBridge19
def q11EdgeS000G012082F04AtanSeries : QI := ⟨((99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Rat) / (5005 * 2 ^ 481)), ((99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G012082F04AtanShifted : QI := ⟨((99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Rat) / (5005 * 2 ^ 481)), ((99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G012082F04AtanPositive : QI := ⟨((934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821 : Rat) / (95462799072265625 * 2 ^ 481)), ((934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G012082F04AtanValue : QI := ⟨((861806820323 : Rat) / 549755813888), ((215451705081 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_bc1a98ea0b82b7b0 : q11EdgeS000G012082F04AtanSeries.lo = N3.frac (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_346f7ab55f4227f2 : q11EdgeS000G012082F04AtanSeries.hi = N3.frac (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanSeries_exact : atser q11EdgeS000G012082F04AtanRatio = q11EdgeS000G012082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082F04AtanRatio q11EdgeS000G012082F04AtanDown q11EdgeS000G012082F04AtanUp q11EdgeS000G012082F04AtanH0 q11EdgeS000G012082F04AtanP6 q11EdgeS000G012082F04AtanSeries
    q11EdgeS000G012082F04AtanDown_exact q11EdgeS000G012082F04AtanUp_exact q11EdgeS000G012082F04AtanH0_exact q11EdgeS000G012082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F04AtanDown = N3.frac (436899663) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G012082F04AtanUp = N3.frac (3495197305) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082F04AtanH0 = N3.frac (925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_741e341401218e0d
  have hBridge7 : q11EdgeS000G012082F04AtanP6 = N3.frac (48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bc614e1993213af3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (436899663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436899663 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (436899663 : Int) * (925886309094140781271237826306214976112119966103612251242366290349062084360182204987435984246336994179315544358973 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (404519416419543942611960517906037857868938263406239615650461163576065377023041175977607700751297941741375922901096854726099 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanH0) = N3.frac (404519416419543942611960517906037857868938263406239615650461163576065377023041175977607700751297941741375922901096854726099) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (436899663 : Int) * (48370493313932905312489458606823440483691380208548512373625353419273847942708327389629547818694764182081 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (21133052228001039535637554156373610647825321009119714775188246997136641870882511543822819136830127571015659538703 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanP6) = N3.frac (21133052228001039535637554156373610647825321009119714775188246997136641870882511543822819136830127571015659538703) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21133052228001039535637554156373610647825321009119714775188246997136641870882511543822819136830127571015659538703 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (21133052228001039535637554156373610647825321009119714775188246997136641870882511543822819136830127571015659538703 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanP6) / (13 : Rat)) = N3.frac (21133052228001039535637554156373610647825321009119714775188246997136641870882511543822819136830127571015659538703) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((404519416419543942611960517906037857868938263406239615650461163576065377023041175977607700751297941741375922901096854726099 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (21133052228001039535637554156373610647825321009119714775188246997136641870882511543822819136830127571015659538703 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanH0) - ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanP6) / (13 : Rat))) = N3.frac (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((404519416419543942611960517906037857868938263406239615650461163576065377023041175977607700751297941741375922901096854726099 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (21133052228001039535637554156373610647825321009119714775188246997136641870882511543822819136830127571015659538703 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (99335024556021443209966888031992824287117567232605844554490446174675155872323167519907004774431106859820854403524361938156113340283912313901899663 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanH0) + ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanP6) / (13 : Rat))) = N3.frac (99335024556021443209966888031992824287117567232605844554490446174675155872323167519907004774431106859820854403524361938156113340283912313901899663) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3495197305 : Int) * 137438953472 - (436899663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G012082F04AtanUp - q11EdgeS000G012082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((99335024556021443209966888031992824287117567232605844554490446174675155872323167519907004774431106859820854403524361938156113340283912313901899663 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanH0) + ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F04AtanUp - q11EdgeS000G012082F04AtanDown)) = N3.frac (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082F04AtanSeries.lo = N3.frac (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bc1a98ea0b82b7b0
  have hBridge52 : q11EdgeS000G012082F04AtanSeries.hi = N3.frac (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_346f7ab55f4227f2
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanH0) - ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanP6) / (13 : Rat))) = q11EdgeS000G012082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanH0) + ((q11EdgeS000G012082F04AtanDown * q11EdgeS000G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F04AtanUp - q11EdgeS000G012082F04AtanDown)) = q11EdgeS000G012082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5c3162679ff20aaf : q11EdgeS000G012082F04AtanShifted.lo = N3.frac (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7b2cfe52ffa14f7 : q11EdgeS000G012082F04AtanShifted.hi = N3.frac (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanShifted_exact : atanS q11EdgeS000G012082F04AtanReduced = q11EdgeS000G012082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082F04AtanReduced q11EdgeS000G012082F04AtanRatio q11EdgeS000G012082F04AtanIndex q11EdgeS000G012082F04AtanSeries q11EdgeS000G012082F04AtanShifted
    q11EdgeS000G012082F04AtanIndex_exact q11EdgeS000G012082F04AtanRatio_exact q11EdgeS000G012082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F04AtanSeries.lo = N3.frac (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bc1a98ea0b82b7b0
  have hBridge5 : q11EdgeS000G012082F04AtanSeries.hi = N3.frac (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_346f7ab55f4227f2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082F04AtanSeries.lo) = N3.frac (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082F04AtanSeries.hi) = N3.frac (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082F04AtanShifted.lo = N3.frac (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5c3162679ff20aaf
  have hBridge17 : q11EdgeS000G012082F04AtanShifted.hi = N3.frac (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7b2cfe52ffa14f7
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082F04AtanSeries.lo) = q11EdgeS000G012082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082F04AtanSeries.hi) = q11EdgeS000G012082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_09fc72ef49b53f56 : q11EdgeS000G012082F04AtanPositive.lo = N3.frac (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61d3723e07497617 : q11EdgeS000G012082F04AtanPositive.hi = N3.frac (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F04AtanPositive_exact : atanP q11EdgeS000G012082F04AtanMagnitude = q11EdgeS000G012082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082F04AtanMagnitude q11EdgeS000G012082F04AtanReduced q11EdgeS000G012082F04AtanShifted q11EdgeS000G012082F04AtanPositive
    q11EdgeS000G012082F04AtanReduced_exact q11EdgeS000G012082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F04AtanMagnitude = N3.frac (89005152690833481373) (282935225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (282935225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282935224999999999 rfl
  have hInt7 : (1 : Int) * 282935225000000000 < (89005152690833481373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88722217465833481372 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082F04AtanShifted.lo = N3.frac (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5c3162679ff20aaf
  have hBridge24 : q11EdgeS000G012082F04AtanShifted.hi = N3.frac (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7b2cfe52ffa14f7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (99335024584441973015431829338237868493988369532918149321990656266150612488722383434028540760740374116245750072521365224401130688388136385395777423 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F04AtanShifted.hi) = N3.frac (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (99335024556021443209966888031976551836902006432163403637790038494476330375146145339530109824243311645580274869635618367420754142054230256057098353 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F04AtanShifted.lo) = N3.frac (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082F04AtanPositive.lo = N3.frac (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09fc72ef49b53f56
  have hBridge46 : q11EdgeS000G012082F04AtanPositive.hi = N3.frac (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61d3723e07497617
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F04AtanShifted.hi) = q11EdgeS000G012082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F04AtanShifted.lo) = q11EdgeS000G012082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082F04AtanValue_exact : atanI q11EdgeS000G012082F04AtanArgument = q11EdgeS000G012082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082F04AtanArgument q11EdgeS000G012082F04AtanMagnitude q11EdgeS000G012082F04AtanPositive q11EdgeS000G012082F04AtanValue
    q11EdgeS000G012082F04AtanMagnitude_exact q11EdgeS000G012082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F04AtanArgument = N3.frac (89005152690833481373) (282935225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (282935225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282935224999999999 rfl
  have hInt7 : (0 : Int) * 282935225000000000 ≤ (89005152690833481373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89005152690833481373 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F04AtanPositive.lo = N3.frac (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09fc72ef49b53f56
  have hBridge10 : q11EdgeS000G012082F04AtanPositive.hi = N3.frac (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61d3723e07497617
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723613640646 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 558974574684959838202428502692560414181256483599647364867434553123920051896413159468661641848499444444152730224856928719085127145717340313816468599329765873156096 rfl
  have hInt13 : (934334046308750831915736868509432639131658581879181511947666362506804594041518636599977454966063386752102184471782320382470282713621249264089986809688630881827821 : Int) * 1099511627776 < ((1723613640646 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37047134540944287700315566792714753675789022078078641070144814816028432630904914898942882604960383576131304132696177497029570054097947007578731400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G012082F04AtanPositive.lo) = N3.frac (1723613640646) 1099511627776 := root129_rdn_cert (1723613640646 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723613640648 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 558974577961623836706807772590907938343377893501906986629985680287252575556860749655503222378003405368921255101442499663630500095677221684938947045711621990121471 rfl
  have hInt17 : (934334046309292910505399581679476140562889800302107512910627901867080932393990504045422483012946518385053669069202317025794747787186928959319628728877099408278547 : Int) * 1099511627776 ≤ (1723613640648 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37047131264280289195936296894367229513667612175819019307593687652695908970457324712101302075456422651362779256110606552484197104138065636456252954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G012082F04AtanPositive.hi) = N3.frac (1723613640648) 1099511627776 := root129_rup_cert (1723613640648 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082F04AtanValue.lo = N3.frac (861806820323) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082F04AtanValue.hi = N3.frac (215451705081) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723613640646 : Int) * 549755813888 = (861806820323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082F04AtanPositive.lo) = q11EdgeS000G012082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723613640648 : Int) * 137438953472 = (215451705081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082F04AtanPositive.hi) = q11EdgeS000G012082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082F04 : EV := ⟨⟨((7118082506581 : Rat) / 1099511627776), ((7118082506803 : Rat) / 1099511627776)⟩, ⟨((2124717759409 : Rat) / 1099511627776), ((2124717759441 : Rat) / 1099511627776)⟩, ⟨((861806820323 : Rat) / 549755813888), ((215451705081 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G012082F04AtU_exact : edge q11EdgeS000G012082F04U q11EdgeS000G012082Y = q11EdgeS000G012082F04 := by
  refine q11Edge082_exact q11EdgeS000G012082F04U q11EdgeS000G012082Y q11EdgeS000G012082F04LogArgument q11EdgeS000G012082F04AtanArgument q11EdgeS000G012082F04LogValue q11EdgeS000G012082F04AtanValue q11EdgeS000G012082F04
    q11EdgeS000G012082F04LogArgument_exact q11EdgeS000G012082F04AtanArgument_exact q11EdgeS000G012082F04LogValue_exact q11EdgeS000G012082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F04U = N3.frac (8633499811010847693181) (1250114904365912845000) := rfl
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
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (8633499811010847693181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633499811010847693181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082F04LogValue.lo = N3.frac (2124717759409) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G012082F04LogValue.hi = N3.frac (2124717759441) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124717759409 : Int) * (1099511627776 : Int) = (2124717759409 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.lo) = N3.frac (2124717759409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124717759441 : Int) * (1099511627776 : Int) = (2124717759441 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.hi) = N3.frac (2124717759441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082F04AtanValue.lo = N3.frac (861806820323) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082F04AtanValue.hi = N3.frac (215451705081) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124717759409 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025206131633 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025206131633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8633499811010847693181 : Int) * (1025206131633 : Int) * (1374515873406403401334097182720000 : Int) = (8851116943700667742926234682494573 : Int) * 1250114904365912845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.lo) - (1 : Rat))) = N3.frac (8851116943700667742926234682494573) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (861806820323 : Int) * (2147681052197505314584526848 : Int) = (73912637942557468857734375 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082F04AtanValue.lo) = N3.frac (73912637942557468857734375) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8851116943700667742926234682494573 : Int) * 2147681052197505314584526848 + (73912637942557468857734375 : Int) * 1374515873406403401334097182720000) * (1374515873406403401334097182720000 : Int) = (8898421031983904522995184682494573 : Int) * 1374515873406403401334097182720000 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F04AtanValue.lo)) = N3.frac (8898421031983904522995184682494573) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124717759441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025206131665 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025206131665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274903174681280680266819436544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8633499811010847693181 : Int) * (1025206131665 : Int) * (274903174681280680266819436544000 : Int) = (1770223388795387947375716361735273 : Int) * 1250114904365912845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.hi) - (1 : Rat))) = N3.frac (1770223388795387947375716361735273) (274903174681280680266819436544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536920263049376328646131712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (215451705081 : Int) * (536920263049376328646131712 : Int) = (18478159485660808399453125 : Int) * 250022980873182569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082F04AtanValue.hi) = N3.frac (18478159485660808399453125) (536920263049376328646131712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274903174681280680266819436544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536920263049376328646131712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274903174681280680266819436544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1770223388795387947375716361735273 : Int) * 536920263049376328646131712 + (18478159485660808399453125 : Int) * 274903174681280680266819436544000) * (274903174681280680266819436544000 : Int) = (1779684206452046281276236361735273 : Int) * 274903174681280680266819436544000 * 536920263049376328646131712 := rfl
  have hBridge77 : ((q11EdgeS000G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F04AtanValue.hi)) = N3.frac (1779684206452046281276236361735273) (274903174681280680266819436544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374515873406403401334097182720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7118082506581 : Int) * 1374515873406403401334097182720000 ≤ (8898421031983904522995184682494573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792218846349739461121732035739648 rfl
  have hInt80 : (8898421031983904522995184682494573 : Int) * 1099511627776 < ((7118082506581 : Int)+1) * 1374515873406403401334097182720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582297027056663940212365146980351 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F04AtanValue.lo))) = N3.frac (7118082506581) 1099511627776 := root129_rdn_cert (7118082506581 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274903174681280680266819436544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7118082506803 : Int)-1) * 274903174681280680266819436544000 < (1779684206452046281276236361735273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169766434708243699857288853454847 rfl
  have hInt84 : (1779684206452046281276236361735273 : Int) * 1099511627776 ≤ (7118082506803 : Int) * 274903174681280680266819436544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105136739973036980409530583089152 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F04AtanValue.hi))) = N3.frac (7118082506803) 1099511627776 := root129_rup_cert (7118082506803 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082F04.g.lo = N3.frac (7118082506581) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7118082506581 : Int) * 1099511627776 = (7118082506581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F04AtanValue.lo))) = q11EdgeS000G012082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082F04.g.hi = N3.frac (7118082506803) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7118082506803 : Int) * 1099511627776 = (7118082506803 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F04AtanValue.hi))) = q11EdgeS000G012082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082F04.l.lo = N3.frac (2124717759409) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124717759409 : Int) * 1099511627776 = (2124717759409 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.lo) = q11EdgeS000G012082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082F04.l.hi = N3.frac (2124717759441) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124717759441 : Int) * 1099511627776 = (2124717759441 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F04LogValue.hi) = q11EdgeS000G012082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082F04.a.lo = N3.frac (861806820323) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861806820323 : Int) * 549755813888 = (861806820323 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082F04AtanValue.lo = q11EdgeS000G012082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082F04.a.hi = N3.frac (215451705081) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215451705081 : Int) * 137438953472 = (215451705081 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G012082F04AtanValue.hi = q11EdgeS000G012082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082F04_exact : edge (q11EdgeS000G012082X + frequencyEdge 4) q11EdgeS000G012082Y = q11EdgeS000G012082F04 := by
  rw [q11EdgeS000G012082F04U_exact]
  exact q11EdgeS000G012082F04AtU_exact

end Li2Lean.P0.Q11Data
end
