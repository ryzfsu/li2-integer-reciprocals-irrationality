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
def q11EdgeS000G012082F00U : Rat := ((3633040193547196313181 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082F00LogArgument : Rat := ((13199734260411054085876026173024879034338761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082F00AtanArgument : Rat := ((3633040193547196313181 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082F00U_exact : q11EdgeS000G012082X + frequencyEdge 0 = q11EdgeS000G012082F00U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 2 + (1 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (3633040193547196313181 : Int) * 1250114904365912845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G012082X + frequencyEdge 0) = N3.frac (3633040193547196313181) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082F00U = N3.frac (3633040193547196313181) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633040193547196313181 : Int) * 1250114904365912845000 = (3633040193547196313181 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X + frequencyEdge 0) = q11EdgeS000G012082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082F00LogArgument_exact : q11EdgeS000G012082F00U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082F00LogArgument := by
  have hBridge1 : q11EdgeS000G012082F00U = N3.frac (3633040193547196313181) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633040193547196313181 : Int) * (3633040193547196313181 : Int) * (1562787274117795418332975970135994025000000 : Int) = (13198981047929449647795401173024879034338761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082F00U * q11EdgeS000G012082F00U) = N3.frac (13198981047929449647795401173024879034338761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00U ^ 2) = (q11EdgeS000G012082F00U * q11EdgeS000G012082F00U) := pow_two q11EdgeS000G012082F00U
  have hBridge8 : (q11EdgeS000G012082F00U ^ 2) = N3.frac (13198981047929449647795401173024879034338761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13198981047929449647795401173024879034338761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (13199734260411054085876026173024879034338761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082F00U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (13199734260411054085876026173024879034338761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082F00LogArgument = N3.frac (13199734260411054085876026173024879034338761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13199734260411054085876026173024879034338761 : Int) * 1562787274117795418332975970135994025000000 = (13199734260411054085876026173024879034338761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082F00U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082F00AtanArgument_exact : q11EdgeS000G012082F00U / q11EdgeS000G012082Y = q11EdgeS000G012082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G012082F00U = N3.frac (3633040193547196313181) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633040193547196313181 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (3633040193547196313181 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082F00U / q11EdgeS000G012082Y) = N3.frac (3633040193547196313181) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082F00AtanArgument = N3.frac (3633040193547196313181) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633040193547196313181 : Int) * 27444716825000000000 = (3633040193547196313181 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082F00U / q11EdgeS000G012082Y) = q11EdgeS000G012082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082F00LogK : Int := 3
def q11EdgeS000G012082F00LogDown : Rat := ((1160847476111 : Rat) / 1099511627776)
def q11EdgeS000G012082F00LogUp : Rat := ((72552967257 : Rat) / 68719476736)
def q11EdgeS000G012082F00LogY : Rat := ((61335848335 : Rat) / 2260359103887)
theorem q11EdgeS000G012082F00LogK_exact : logRed q11EdgeS000G012082F00LogArgument = q11EdgeS000G012082F00LogK := by
  have hBridge1 : q11EdgeS000G012082F00LogArgument = N3.frac (13199734260411054085876026173024879034338761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-205706748551188024084881548530837789217159 : Int) * 13199734260411054085876026173024879034338761 + (1737456185763779227230828542331321054162936 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082F00LogArgument.num = (13199734260411054085876026173024879034338761 : Int) ∧ q11EdgeS000G012082F00LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (-205706748551188024084881548530837789217159) (1737456185763779227230828542331321054162936) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13199734260411054085876026173024879034338761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13199734260411054085876026173024879034338761 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13199734260411054085876026173024879034338761 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12502298192942363346663807761087952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13199734260411054085876026173024879034338761 : Int) * 1 * (12502298192942363346663807761087952200000000 : Int) = (13199734260411054085876026173024879034338761 : Int) * 1562787274117795418332975970135994025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082F00LogArgument / pow2z (3 : Int)) = N3.frac (13199734260411054085876026173024879034338761) (12502298192942363346663807761087952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12502298192942363346663807761087952200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12502298192942363346663807761087952199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13199734260411054085876026173024879034338761 : Int) * 3 ≤ (4 : Int) * 12502298192942363346663807761087952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10409989990536291129027152525277171696983717 rfl
  have hBridge42 : (q11EdgeS000G012082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12502298192942363346663807761087952200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12502298192942363346663807761087952199999999 rfl
  have hInt45 : (2 : Int) * 12502298192942363346663807761087952200000000 ≤ (13199734260411054085876026173024879034338761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14594606395348435564300462996898732703016283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G012082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13199734260411054085876026173024879034338761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G012082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G012082F00LogDown_exact : rdn (q11EdgeS000G012082F00LogArgument / pow2z q11EdgeS000G012082F00LogK) = q11EdgeS000G012082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogArgument = N3.frac (13199734260411054085876026173024879034338761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12502298192942363346663807761087952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13199734260411054085876026173024879034338761 : Int) * 1 * (12502298192942363346663807761087952200000000 : Int) = (13199734260411054085876026173024879034338761 : Int) * 1562787274117795418332975970135994025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F00LogArgument / pow2z q11EdgeS000G012082F00LogK) = N3.frac (13199734260411054085876026173024879034338761) (12502298192942363346663807761087952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12502298192942363346663807761087952200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160847476111 : Int) * 12502298192942363346663807761087952200000000 ≤ (13199734260411054085876026173024879034338761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10934948959328636949121581931896212721025536 rfl
  have hInt18 : (13199734260411054085876026173024879034338761 : Int) * 1099511627776 < ((1160847476111 : Int)+1) * 12502298192942363346663807761087952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567349233613726397542225829191739478974463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082F00LogArgument / pow2z q11EdgeS000G012082F00LogK)) = N3.frac (1160847476111) 1099511627776 := root129_rdn_cert (1160847476111 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F00LogDown = N3.frac (1160847476111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160847476111 : Int) * 1099511627776 = (1160847476111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082F00LogArgument / pow2z q11EdgeS000G012082F00LogK)) = q11EdgeS000G012082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F00LogUp_exact : rup (q11EdgeS000G012082F00LogArgument / pow2z q11EdgeS000G012082F00LogK) = q11EdgeS000G012082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogArgument = N3.frac (13199734260411054085876026173024879034338761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12502298192942363346663807761087952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13199734260411054085876026173024879034338761 : Int) * 1 * (12502298192942363346663807761087952200000000 : Int) = (13199734260411054085876026173024879034338761 : Int) * 1562787274117795418332975970135994025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F00LogArgument / pow2z q11EdgeS000G012082F00LogK) = N3.frac (13199734260411054085876026173024879034338761) (12502298192942363346663807761087952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12502298192942363346663807761087952200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160847476112 : Int)-1) * 12502298192942363346663807761087952200000000 < (13199734260411054085876026173024879034338761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10934948959328636949121581931896212721025535 rfl
  have hInt18 : (13199734260411054085876026173024879034338761 : Int) * 1099511627776 ≤ (1160847476112 : Int) * 12502298192942363346663807761087952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1567349233613726397542225829191739478974464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082F00LogArgument / pow2z q11EdgeS000G012082F00LogK)) = N3.frac (1160847476112) 1099511627776 := root129_rup_cert (1160847476112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F00LogUp = N3.frac (72552967257) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160847476112 : Int) * 68719476736 = (72552967257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082F00LogArgument / pow2z q11EdgeS000G012082F00LogK)) = q11EdgeS000G012082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F00LogY_exact : logCoordinate q11EdgeS000G012082F00LogDown = q11EdgeS000G012082F00LogY := by
  have hBridge1 : q11EdgeS000G012082F00LogDown = N3.frac (1160847476111) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160847476111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61335848335 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082F00LogDown - (1 : Rat)) = N3.frac (61335848335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160847476111 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260359103887 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082F00LogDown + (1 : Rat)) = N3.frac (2260359103887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61335848335 : Int) * 1099511627776 * (2260359103887 : Int) = (61335848335 : Int) * 1099511627776 * (2260359103887 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082F00LogDown - (1 : Rat)) / (q11EdgeS000G012082F00LogDown + (1 : Rat))) = N3.frac (61335848335) (2260359103887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082F00LogDown = ((q11EdgeS000G012082F00LogDown - (1 : Rat)) / (q11EdgeS000G012082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082F00LogDown = N3.frac (61335848335) (2260359103887) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt23 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61335848335 : Int) * 2260359103887 = (61335848335 : Int) * 2260359103887 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082F00LogDown = q11EdgeS000G012082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082F00LogH0 : Rat := ((268146273216290495964047488645386567462198532607494489890620783357520469394103727690892612403501760182099982369159811740581148 : Rat) / 268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373)
def q11EdgeS000G012082F00LogH1 : Rat := ((17497698498835268060098826493004031867504927732166930107322626109832743136245263886896041272474721999 : Rat) / 52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717)
def q11EdgeS000G012082F00LogH2 : Rat := ((10275048028020748919192489216458620127079359777343993871639471040266562076768 : Rat) / 51348217983203861925307265062179971884387271655989253804478796514986104434465)
def q11EdgeS000G012082F00LogH3 : Rat := ((287310335913488956403885388095538138576557650487671 : Rat) / 2010020513256150142602448243677396545734777441942797)
def q11EdgeS000G012082F00LogH4 : Rat := ((6248368315599113927116276 : Rat) / 56201456063773258243596459)
def q11EdgeS000G012082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F00LogP1 : Rat := ((3762086290974122272225 : Rat) / 5109223278524841658508769)
def q11EdgeS000G012082F00LogP2 : Rat := ((14153293260735428191191554791744797006450625 : Rat) / 26104162509820131722109717450355799295256849895361)
def q11EdgeS000G012082F00LogP3 : Rat := ((53245910548349187905975621729968745080765966206676310807271390625 : Rat) / 133371994761568472533265623538129797102304601703868191699944926012950920609)
def q11EdgeS000G012082F00LogP4 : Rat := ((200315710124378889323751702230243960291908823501047789500509622828206562337860562890625 : Rat) / 681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321)
def q11EdgeS000G012082F00LogP5 : Rat := ((753604986925672008999038051359438028207731429538958586946040352431616865044185878908715921699483139150390625 : Rat) / 3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849)
def q11EdgeS000G012082F00LogP6 : Rat := ((2835126990122803316316164710798881262454431705307406105282509202545806022092738363761553853918156074886782517574285621621337890625 : Rat) / 17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881)
theorem q11EdgeS000G012082F00LogH6_exact : hsum (q11EdgeS000G012082F00LogY ^ 2) 6 0 = q11EdgeS000G012082F00LogH6 := by
  have hBridge1 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt2 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge6 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge8 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082F00LogH5_exact : hsum (q11EdgeS000G012082F00LogY ^ 2) 5 1 = q11EdgeS000G012082F00LogH5 := by
  have hBridge1 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt2 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge6 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge8 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762086290974122272225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109223278524841658508769 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH6)) = q11EdgeS000G012082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 5 0 q11EdgeS000G012082F00LogH6 q11EdgeS000G012082F00LogH5 q11EdgeS000G012082F00LogH6_exact hBridge32
theorem q11EdgeS000G012082F00LogH4_exact : hsum (q11EdgeS000G012082F00LogY ^ 2) 4 2 = q11EdgeS000G012082F00LogH4 := by
  have hBridge1 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt2 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge6 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge8 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogH4 = N3.frac (6248368315599113927116276) (56201456063773258243596459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56201456063773258243596459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762086290974122272225 : Int) * (1 : Int) * (56201456063773258243596459 : Int) = (3762086290974122272225 : Int) * 5109223278524841658508769 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH5) = N3.frac (3762086290974122272225) (56201456063773258243596459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56201456063773258243596459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56201456063773258243596459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56201456063773258243596459 + (3762086290974122272225 : Int) * 9) * (56201456063773258243596459 : Int) = (6248368315599113927116276 : Int) * 9 * 56201456063773258243596459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH5)) = N3.frac (6248368315599113927116276) (56201456063773258243596459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56201456063773258243596459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56201456063773258243596459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6248368315599113927116276 : Int) * 56201456063773258243596459 = (6248368315599113927116276 : Int) * 56201456063773258243596459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH5)) = q11EdgeS000G012082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 4 1 q11EdgeS000G012082F00LogH5 q11EdgeS000G012082F00LogH4 q11EdgeS000G012082F00LogH5_exact hBridge32
theorem q11EdgeS000G012082F00LogH3_exact : hsum (q11EdgeS000G012082F00LogY ^ 2) 3 3 = q11EdgeS000G012082F00LogH3 := by
  have hBridge1 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt2 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge6 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge8 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogH3 = N3.frac (287310335913488956403885388095538138576557650487671) (2010020513256150142602448243677396545734777441942797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F00LogH4 = N3.frac (6248368315599113927116276) (56201456063773258243596459) := rfl
  have hInt19 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56201456063773258243596459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287145787608021448943206891953913792247825348848971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762086290974122272225 : Int) * (6248368315599113927116276 : Int) * (287145787608021448943206891953913792247825348848971 : Int) = (23506900781072494382642305946335189818900234100 : Int) * 5109223278524841658508769 * 56201456063773258243596459 := rfl
  have hBridge23 : ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH4) = N3.frac (23506900781072494382642305946335189818900234100) (287145787608021448943206891953913792247825348848971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287145787608021448943206891953913792247825348848971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2010020513256150142602448243677396545734777441942797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287145787608021448943206891953913792247825348848971 + (23506900781072494382642305946335189818900234100 : Int) * 7) * (2010020513256150142602448243677396545734777441942797 : Int) = (287310335913488956403885388095538138576557650487671 : Int) * 7 * 287145787608021448943206891953913792247825348848971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH4)) = N3.frac (287310335913488956403885388095538138576557650487671) (2010020513256150142602448243677396545734777441942797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2010020513256150142602448243677396545734777441942797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2010020513256150142602448243677396545734777441942797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287310335913488956403885388095538138576557650487671 : Int) * 2010020513256150142602448243677396545734777441942797 = (287310335913488956403885388095538138576557650487671 : Int) * 2010020513256150142602448243677396545734777441942797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH4)) = q11EdgeS000G012082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 3 2 q11EdgeS000G012082F00LogH4 q11EdgeS000G012082F00LogH3 q11EdgeS000G012082F00LogH4_exact hBridge32
theorem q11EdgeS000G012082F00LogH2_exact : hsum (q11EdgeS000G012082F00LogY ^ 2) 2 4 = q11EdgeS000G012082F00LogH2 := by
  have hBridge1 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt2 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge6 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge8 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogH2 = N3.frac (10275048028020748919192489216458620127079359777343993871639471040266562076768) (51348217983203861925307265062179971884387271655989253804478796514986104434465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F00LogH3 = N3.frac (287310335913488956403885388095538138576557650487671) (2010020513256150142602448243677396545734777441942797) := rfl
  have hInt19 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2010020513256150142602448243677396545734777441942797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10269643596640772385061453012435994376877454331197850760895759302997220886893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762086290974122272225 : Int) * (287310335913488956403885388095538138576557650487671 : Int) * (10269643596640772385061453012435994376877454331197850760895759302997220886893 : Int) = (1080886275995306826207240804525150040381089229228622148742347453868237975 : Int) * 5109223278524841658508769 * 2010020513256150142602448243677396545734777441942797 := rfl
  have hBridge23 : ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH3) = N3.frac (1080886275995306826207240804525150040381089229228622148742347453868237975) (10269643596640772385061453012435994376877454331197850760895759302997220886893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10269643596640772385061453012435994376877454331197850760895759302997220886893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51348217983203861925307265062179971884387271655989253804478796514986104434465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10269643596640772385061453012435994376877454331197850760895759302997220886893 + (1080886275995306826207240804525150040381089229228622148742347453868237975 : Int) * 5) * (51348217983203861925307265062179971884387271655989253804478796514986104434465 : Int) = (10275048028020748919192489216458620127079359777343993871639471040266562076768 : Int) * 5 * 10269643596640772385061453012435994376877454331197850760895759302997220886893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH3)) = N3.frac (10275048028020748919192489216458620127079359777343993871639471040266562076768) (51348217983203861925307265062179971884387271655989253804478796514986104434465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51348217983203861925307265062179971884387271655989253804478796514986104434465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51348217983203861925307265062179971884387271655989253804478796514986104434465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10275048028020748919192489216458620127079359777343993871639471040266562076768 : Int) * 51348217983203861925307265062179971884387271655989253804478796514986104434465 = (10275048028020748919192489216458620127079359777343993871639471040266562076768 : Int) * 51348217983203861925307265062179971884387271655989253804478796514986104434465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH3)) = q11EdgeS000G012082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 2 3 q11EdgeS000G012082F00LogH3 q11EdgeS000G012082F00LogH2 q11EdgeS000G012082F00LogH3_exact hBridge32
theorem q11EdgeS000G012082F00LogH1_exact : hsum (q11EdgeS000G012082F00LogY ^ 2) 1 5 = q11EdgeS000G012082F00LogH1 := by
  have hBridge1 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt2 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge6 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge8 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogH1 = N3.frac (17497698498835268060098826493004031867504927732166930107322626109832743136245263886896041272474721999) (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F00LogH2 = N3.frac (10275048028020748919192489216458620127079359777343993871639471040266562076768) (51348217983203861925307265062179971884387271655989253804478796514986104434465) := rfl
  have hInt19 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51348217983203861925307265062179971884387271655989253804478796514986104434465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762086290974122272225 : Int) * (10275048028020748919192489216458620127079359777343993871639471040266562076768 : Int) * (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 : Int) = (7731123465063509695340591791764363528018759613240391231508695041827357530036873646126051808833760 : Int) * 5109223278524841658508769 * 51348217983203861925307265062179971884387271655989253804478796514986104434465 := rfl
  have hBridge23 : ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH2) = N3.frac (7731123465063509695340591791764363528018759613240391231508695041827357530036873646126051808833760) (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 + (7731123465063509695340591791764363528018759613240391231508695041827357530036873646126051808833760 : Int) * 3) * (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 : Int) = (17497698498835268060098826493004031867504927732166930107322626109832743136245263886896041272474721999 : Int) * 3 * 52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH2)) = N3.frac (17497698498835268060098826493004031867504927732166930107322626109832743136245263886896041272474721999) (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17497698498835268060098826493004031867504927732166930107322626109832743136245263886896041272474721999 : Int) * 52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 = (17497698498835268060098826493004031867504927732166930107322626109832743136245263886896041272474721999 : Int) * 52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH2)) = q11EdgeS000G012082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 1 4 q11EdgeS000G012082F00LogH2 q11EdgeS000G012082F00LogH1 q11EdgeS000G012082F00LogH2_exact hBridge32
theorem q11EdgeS000G012082F00LogH0_exact : hsum (q11EdgeS000G012082F00LogY ^ 2) 0 6 = q11EdgeS000G012082F00LogH0 := by
  have hBridge1 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt2 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge6 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge8 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F00LogH0 = N3.frac (268146273216290495964047488645386567462198532607494489890620783357520469394103727690892612403501760182099982369159811740581148) (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F00LogH1 = N3.frac (17497698498835268060098826493004031867504927732166930107322626109832743136245263886896041272474721999) (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717) := rfl
  have hInt19 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762086290974122272225 : Int) * (17497698498835268060098826493004031867504927732166930107322626109832743136245263886896041272474721999 : Int) * (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 : Int) = (65827851646066640757766074033089685924884500717486210091989546473745676803224293504907716738849213130699750252541074177775 : Int) * 5109223278524841658508769 * 52469902126110613651210457703636802511930726917661069148273352244372747336145681039749745661997664717 := rfl
  have hBridge23 : ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH1) = N3.frac (65827851646066640757766074033089685924884500717486210091989546473745676803224293504907716738849213130699750252541074177775) (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 + (65827851646066640757766074033089685924884500717486210091989546473745676803224293504907716738849213130699750252541074177775 : Int) * 1) * (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 : Int) = (268146273216290495964047488645386567462198532607494489890620783357520469394103727690892612403501760182099982369159811740581148 : Int) * 1 * 268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH1)) = N3.frac (268146273216290495964047488645386567462198532607494489890620783357520469394103727690892612403501760182099982369159811740581148) (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268146273216290495964047488645386567462198532607494489890620783357520469394103727690892612403501760182099982369159811740581148 : Int) * 268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 = (268146273216290495964047488645386567462198532607494489890620783357520469394103727690892612403501760182099982369159811740581148 : Int) * 268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F00LogY ^ 2) * q11EdgeS000G012082F00LogH1)) = q11EdgeS000G012082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 0 5 q11EdgeS000G012082F00LogH1 q11EdgeS000G012082F00LogH0 q11EdgeS000G012082F00LogH1_exact hBridge32
theorem q11EdgeS000G012082F00LogP0_exact : (q11EdgeS000G012082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F00LogP0 := by
  have hBridge1 : q11EdgeS000G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082F00LogP1_exact : (q11EdgeS000G012082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F00LogP1 := by
  have hBridge1 : q11EdgeS000G012082F00LogP1 = N3.frac (3762086290974122272225) (5109223278524841658508769) := rfl
  have hBridge2 : q11EdgeS000G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt4 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge8 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge10 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3762086290974122272225 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 1 * 5109223278524841658508769 := rfl
  have hBridge15 : (q11EdgeS000G012082F00LogP0 * (q11EdgeS000G012082F00LogY ^ 2)) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3762086290974122272225 : Int) * 5109223278524841658508769 = (3762086290974122272225 : Int) * 5109223278524841658508769 := rfl
  have hBridge19 : (q11EdgeS000G012082F00LogP0 * (q11EdgeS000G012082F00LogY ^ 2)) = q11EdgeS000G012082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 0 q11EdgeS000G012082F00LogP0 q11EdgeS000G012082F00LogP1 q11EdgeS000G012082F00LogP0_exact hBridge19
theorem q11EdgeS000G012082F00LogP2_exact : (q11EdgeS000G012082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F00LogP2 := by
  have hBridge1 : q11EdgeS000G012082F00LogP2 = N3.frac (14153293260735428191191554791744797006450625) (26104162509820131722109717450355799295256849895361) := rfl
  have hBridge2 : q11EdgeS000G012082F00LogP1 = N3.frac (3762086290974122272225) (5109223278524841658508769) := rfl
  have hBridge3 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt4 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge8 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge10 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge9.trans hBridge8
  have hInt11 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26104162509820131722109717450355799295256849895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3762086290974122272225 : Int) * (3762086290974122272225 : Int) * (26104162509820131722109717450355799295256849895361 : Int) = (14153293260735428191191554791744797006450625 : Int) * 5109223278524841658508769 * 5109223278524841658508769 := rfl
  have hBridge15 : (q11EdgeS000G012082F00LogP1 * (q11EdgeS000G012082F00LogY ^ 2)) = N3.frac (14153293260735428191191554791744797006450625) (26104162509820131722109717450355799295256849895361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26104162509820131722109717450355799295256849895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26104162509820131722109717450355799295256849895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14153293260735428191191554791744797006450625 : Int) * 26104162509820131722109717450355799295256849895361 = (14153293260735428191191554791744797006450625 : Int) * 26104162509820131722109717450355799295256849895361 := rfl
  have hBridge19 : (q11EdgeS000G012082F00LogP1 * (q11EdgeS000G012082F00LogY ^ 2)) = q11EdgeS000G012082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 1 q11EdgeS000G012082F00LogP1 q11EdgeS000G012082F00LogP2 q11EdgeS000G012082F00LogP1_exact hBridge19
theorem q11EdgeS000G012082F00LogP3_exact : (q11EdgeS000G012082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F00LogP3 := by
  have hBridge1 : q11EdgeS000G012082F00LogP3 = N3.frac (53245910548349187905975621729968745080765966206676310807271390625) (133371994761568472533265623538129797102304601703868191699944926012950920609) := rfl
  have hBridge2 : q11EdgeS000G012082F00LogP2 = N3.frac (14153293260735428191191554791744797006450625) (26104162509820131722109717450355799295256849895361) := rfl
  have hBridge3 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt4 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge8 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge10 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge9.trans hBridge8
  have hInt11 : (26104162509820131722109717450355799295256849895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133371994761568472533265623538129797102304601703868191699944926012950920609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14153293260735428191191554791744797006450625 : Int) * (3762086290974122272225 : Int) * (133371994761568472533265623538129797102304601703868191699944926012950920609 : Int) = (53245910548349187905975621729968745080765966206676310807271390625 : Int) * 26104162509820131722109717450355799295256849895361 * 5109223278524841658508769 := rfl
  have hBridge15 : (q11EdgeS000G012082F00LogP2 * (q11EdgeS000G012082F00LogY ^ 2)) = N3.frac (53245910548349187905975621729968745080765966206676310807271390625) (133371994761568472533265623538129797102304601703868191699944926012950920609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133371994761568472533265623538129797102304601703868191699944926012950920609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133371994761568472533265623538129797102304601703868191699944926012950920609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53245910548349187905975621729968745080765966206676310807271390625 : Int) * 133371994761568472533265623538129797102304601703868191699944926012950920609 = (53245910548349187905975621729968745080765966206676310807271390625 : Int) * 133371994761568472533265623538129797102304601703868191699944926012950920609 := rfl
  have hBridge19 : (q11EdgeS000G012082F00LogP2 * (q11EdgeS000G012082F00LogY ^ 2)) = q11EdgeS000G012082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 2 q11EdgeS000G012082F00LogP2 q11EdgeS000G012082F00LogP3 q11EdgeS000G012082F00LogP2_exact hBridge19
theorem q11EdgeS000G012082F00LogP4_exact : (q11EdgeS000G012082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F00LogP4 := by
  have hBridge1 : q11EdgeS000G012082F00LogP4 = N3.frac (200315710124378889323751702230243960291908823501047789500509622828206562337860562890625) (681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321) := rfl
  have hBridge2 : q11EdgeS000G012082F00LogP3 = N3.frac (53245910548349187905975621729968745080765966206676310807271390625) (133371994761568472533265623538129797102304601703868191699944926012950920609) := rfl
  have hBridge3 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt4 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge8 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge10 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge9.trans hBridge8
  have hInt11 : (133371994761568472533265623538129797102304601703868191699944926012950920609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53245910548349187905975621729968745080765966206676310807271390625 : Int) * (3762086290974122272225 : Int) * (681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321 : Int) = (200315710124378889323751702230243960291908823501047789500509622828206562337860562890625 : Int) * 133371994761568472533265623538129797102304601703868191699944926012950920609 * 5109223278524841658508769 := rfl
  have hBridge15 : (q11EdgeS000G012082F00LogP3 * (q11EdgeS000G012082F00LogY ^ 2)) = N3.frac (200315710124378889323751702230243960291908823501047789500509622828206562337860562890625) (681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200315710124378889323751702230243960291908823501047789500509622828206562337860562890625 : Int) * 681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321 = (200315710124378889323751702230243960291908823501047789500509622828206562337860562890625 : Int) * 681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321 := rfl
  have hBridge19 : (q11EdgeS000G012082F00LogP3 * (q11EdgeS000G012082F00LogY ^ 2)) = q11EdgeS000G012082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 3 q11EdgeS000G012082F00LogP3 q11EdgeS000G012082F00LogP4 q11EdgeS000G012082F00LogP3_exact hBridge19
theorem q11EdgeS000G012082F00LogP5_exact : (q11EdgeS000G012082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F00LogP5 := by
  have hBridge1 : q11EdgeS000G012082F00LogP5 = N3.frac (753604986925672008999038051359438028207731429538958586946040352431616865044185878908715921699483139150390625) (3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849) := rfl
  have hBridge2 : q11EdgeS000G012082F00LogP4 = N3.frac (200315710124378889323751702230243960291908823501047789500509622828206562337860562890625) (681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321) := rfl
  have hBridge3 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt4 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge8 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge10 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge9.trans hBridge8
  have hInt11 : (681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200315710124378889323751702230243960291908823501047789500509622828206562337860562890625 : Int) * (3762086290974122272225 : Int) * (3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849 : Int) = (753604986925672008999038051359438028207731429538958586946040352431616865044185878908715921699483139150390625 : Int) * 681427300339098878587148801345932500154944505424169729198355223952892822547346507009736956649320321 * 5109223278524841658508769 := rfl
  have hBridge15 : (q11EdgeS000G012082F00LogP4 * (q11EdgeS000G012082F00LogY ^ 2)) = N3.frac (753604986925672008999038051359438028207731429538958586946040352431616865044185878908715921699483139150390625) (3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (753604986925672008999038051359438028207731429538958586946040352431616865044185878908715921699483139150390625 : Int) * 3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849 = (753604986925672008999038051359438028207731429538958586946040352431616865044185878908715921699483139150390625 : Int) * 3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849 := rfl
  have hBridge19 : (q11EdgeS000G012082F00LogP4 * (q11EdgeS000G012082F00LogY ^ 2)) = q11EdgeS000G012082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 4 q11EdgeS000G012082F00LogP4 q11EdgeS000G012082F00LogP5 q11EdgeS000G012082F00LogP4_exact hBridge19
theorem q11EdgeS000G012082F00LogP6_exact : (q11EdgeS000G012082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F00LogP6 := by
  have hBridge1 : q11EdgeS000G012082F00LogP6 = N3.frac (2835126990122803316316164710798881262454431705307406105282509202545806022092738363761553853918156074886782517574285621621337890625) (17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881) := rfl
  have hBridge2 : q11EdgeS000G012082F00LogP5 = N3.frac (753604986925672008999038051359438028207731429538958586946040352431616865044185878908715921699483139150390625) (3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849) := rfl
  have hBridge3 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hInt4 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge8 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge10 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge9.trans hBridge8
  have hInt11 : (3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (753604986925672008999038051359438028207731429538958586946040352431616865044185878908715921699483139150390625 : Int) * (3762086290974122272225 : Int) * (17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881 : Int) = (2835126990122803316316164710798881262454431705307406105282509202545806022092738363761553853918156074886782517574285621621337890625 : Int) * 3481564225514862718484282111316278932159398027360740307539334984559048359964941602563476684243674168428172501544250268394849 * 5109223278524841658508769 := rfl
  have hBridge15 : (q11EdgeS000G012082F00LogP5 * (q11EdgeS000G012082F00LogY ^ 2)) = N3.frac (2835126990122803316316164710798881262454431705307406105282509202545806022092738363761553853918156074886782517574285621621337890625) (17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2835126990122803316316164710798881262454431705307406105282509202545806022092738363761553853918156074886782517574285621621337890625 : Int) * 17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881 = (2835126990122803316316164710798881262454431705307406105282509202545806022092738363761553853918156074886782517574285621621337890625 : Int) * 17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881 := rfl
  have hBridge19 : (q11EdgeS000G012082F00LogP5 * (q11EdgeS000G012082F00LogY ^ 2)) = q11EdgeS000G012082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00LogY ^ 2) 5 q11EdgeS000G012082F00LogP5 q11EdgeS000G012082F00LogP6 q11EdgeS000G012082F00LogP5_exact hBridge19
def q11EdgeS000G012082F00LogPositive : QI := ⟨((293257034961 : Rat) / 137438953472), ((1173028139845 : Rat) / 549755813888)⟩
theorem q11EdgeS000G012082F00LogPositive_exact : logPos q11EdgeS000G012082F00LogArgument q11EdgeS000G012082F00LogK = q11EdgeS000G012082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082F00LogArgument q11EdgeS000G012082F00LogK q11EdgeS000G012082F00LogDown q11EdgeS000G012082F00LogUp q11EdgeS000G012082F00LogY q11EdgeS000G012082F00LogH0 q11EdgeS000G012082F00LogP6 q11EdgeS000G012082F00LogPositive
    q11EdgeS000G012082F00LogDown_exact q11EdgeS000G012082F00LogUp_exact q11EdgeS000G012082F00LogY_exact q11EdgeS000G012082F00LogH0_exact q11EdgeS000G012082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F00LogDown = N3.frac (1160847476111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082F00LogUp = N3.frac (72552967257) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G012082F00LogY = N3.frac (61335848335) (2260359103887) := rfl
  have hBridge7 : q11EdgeS000G012082F00LogH0 = N3.frac (268146273216290495964047488645386567462198532607494489890620783357520469394103727690892612403501760182099982369159811740581148) (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373) := rfl
  have hBridge8 : q11EdgeS000G012082F00LogP6 = N3.frac (2835126990122803316316164710798881262454431705307406105282509202545806022092738363761553853918156074886782517574285621621337890625) (17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160847476111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160847476110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260359103887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260359103886 rfl
  have hInt15 : (0 : Int) * 2260359103887 ≤ (61335848335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61335848335 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G012082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61335848335 : Int) * (268146273216290495964047488645386567462198532607494489890620783357520469394103727690892612403501760182099982369159811740581148 : Int) * (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 : Int) = (16446979145589866511752746376291065099307655041672834116279307107015767592414755584906729035153123785434826500400960194297437658488188580 : Int) * 2260359103887 * 268080445364644429323289722571353477776273648106777003680528793811046723717300503397387704686762910968969282618907270666403373 := rfl
  have hBridge21 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0) = N3.frac (16446979145589866511752746376291065099307655041672834116279307107015767592414755584906729035153123785434826500400960194297437658488188580) (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16446979145589866511752746376291065099307655041672834116279307107015767592414755584906729035153123785434826500400960194297437658488188580 : Int) * (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 : Int) = (32893958291179733023505492752582130198615310083345668232558614214031535184829511169813458070306247570869653000801920388594875316976377160 : Int) * 1 * 605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) = N3.frac (32893958291179733023505492752582130198615310083345668232558614214031535184829511169813458070306247570869653000801920388594875316976377160) (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40207468881793875282256484919519374399571966908521565918927900551492108813596033409959492985386516100741164290132409593522734296681117906657113277223692925434447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61335848335 : Int) * (2835126990122803316316164710798881262454431705307406105282509202545806022092738363761553853918156074886782517574285621621337890625 : Int) * (40207468881793875282256484919519374399571966908521565918927900551492108813596033409959492985386516100741164290132409593522734296681117906657113277223692925434447 : Int) = (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375 : Int) * 2260359103887 * 17788088986679848078578273442518768601193285330496055179590594285847531405300458160633242795361631412977921511624957590958234972764486212620620930881 := rfl
  have hBridge31 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) = N3.frac (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375) (40207468881793875282256484919519374399571966908521565918927900551492108813596033409959492985386516100741164290132409593522734296681117906657113277223692925434447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260359103887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61335848335 : Int) * (61335848335 : Int) * (5109223278524841658508769 : Int) = (3762086290974122272225 : Int) * 2260359103887 * 2260359103887 := rfl
  have hBridge36 : (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) = N3.frac (3762086290974122272225) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G012082F00LogY ^ 2) = (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogY) := pow_two q11EdgeS000G012082F00LogY
  have hBridge38 : (q11EdgeS000G012082F00LogY ^ 2) = N3.frac (3762086290974122272225) (5109223278524841658508769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109223278524841658508769 - (3762086290974122272225 : Int) * 1) * (5109223278524841658508769 : Int) = (5105461192233867536236544 : Int) * 1 * 5109223278524841658508769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2)) = N3.frac (5105461192233867536236544) (5109223278524841658508769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40207468881793875282256484919519374399571966908521565918927900551492108813596033409959492985386516100741164290132409593522734296681117906657113277223692925434447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109223278524841658508769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40177862822471559075883743463346305531731075254234698466836008137736924826761909120325587400940243886337344449167084394973876211505736739182691948638557303734272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105461192233867536236544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375 : Int) * 5109223278524841658508769 * (40177862822471559075883743463346305531731075254234698466836008137736924826761909120325587400940243886337344449167084394973876211505736739182691948638557303734272 : Int) = (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375 : Int) * 40207468881793875282256484919519374399571966908521565918927900551492108813596033409959492985386516100741164290132409593522734296681117906657113277223692925434447 * (5105461192233867536236544 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))) = N3.frac (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375) (40177862822471559075883743463346305531731075254234698466836008137736924826761909120325587400940243886337344449167084394973876211505736739182691948638557303734272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40177862822471559075883743463346305531731075254234698466836008137736924826761909120325587400940243886337344449167084394973876211505736739182691948638557303734272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375 : Int) * (20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136 : Int) = (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375 : Int) * 1 * 40177862822471559075883743463346305531731075254234698466836008137736924826761909120325587400940243886337344449167084394973876211505736739182691948638557303734272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2)))) = N3.frac (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375) (20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G012082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G012082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G012082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G012082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((72552967257 : Int) * 1099511627776 - (1160847476111 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G012082F00LogUp - q11EdgeS000G012082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160847476111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160847476111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160847476111 : Int) = (1 : Int) * 1099511627776 * (1160847476111 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G012082F00LogUp - q11EdgeS000G012082F00LogDown) / q11EdgeS000G012082F00LogDown) = N3.frac (1) (1160847476111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (515615906221718341473841374446277587657215465762678630324395437767623868610111167044178371645399796541329253764310916402164744714323621486177880007528152064589824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((32893958291179733023505492752582130198615310083345668232558614214031535184829511169813458070306247570869653000801920388594875316976377160 : Int) * 20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136 - (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375 : Int) * 605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851) * (515615906221718341473841374446277587657215465762678630324395437767623868610111167044178371645399796541329253764310916402164744714323621486177880007528152064589824 : Int) = (27989804585762931967379023779119509441402855298734680054660239226451747893826582481831553557989949843483034432393015255009231681230997692107976374013918315265215 : Int) * 605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 * 20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) = N3.frac (27989804585762931967379023779119509441402855298734680054660239226451747893826582481831553557989949843483034432393015255009231681230997692107976374013918315265215) (515615906221718341473841374446277587657215465762678630324395437767623868610111167044178371645399796541329253764310916402164744714323621486177880007528152064589824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G012082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (515615906221718341473841374446277587657215465762678630324395437767623868610111167044178371645399796541329253764310916402164744714323621486177880007528152064589824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (245864823447093172776146590445650857761962635880793872034261435397922453217559417268838105986308954497017504579692323876459476811563311331833782199634624512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((27989804585762931967379023779119509441402855298734680054660239226451747893826582481831553557989949843483034432393015255009231681230997692107976374013918315265215 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 515615906221718341473841374446277587657215465762678630324395437767623868610111167044178371645399796541329253764310916402164744714323621486177880007528152064589824) * (245864823447093172776146590445650857761962635880793872034261435397922453217559417268838105986308954497017504579692323876459476811563311331833782199634624512000000000000000000000 : Int) = (524608106391000092438187788743680067188501528801856979345738580012376677908878208071072019683337560433215731126839099206795841213938638866765528872324494202785208834802574685387 : Int) * 515615906221718341473841374446277587657215465762678630324395437767623868610111167044178371645399796541329253764310916402164744714323621486177880007528152064589824 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) + ((q11EdgeS000G012082F00LogK : Rat) * L2.lo)) = N3.frac (524608106391000092438187788743680067188501528801856979345738580012376677908878208071072019683337560433215731126839099206795841213938638866765528872324494202785208834802574685387) (245864823447093172776146590445650857761962635880793872034261435397922453217559417268838105986308954497017504579692323876459476811563311331833782199634624512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((32893958291179733023505492752582130198615310083345668232558614214031535184829511169813458070306247570869653000801920388594875316976377160 : Int) * 20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136 + (173894919076637307234603309610439317801578352925350475425861026775591354061409859584514727287858766512114594794065854983737577659163818359375 : Int) * 605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851) * (1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472 : Int) = (83969413757288795928916888875160673638337475576211695105423784029859216897062345568935729199426967906464371299509295807893342641979134743819516081552982973139395 : Int) * 605958075254055545217577663130261384443098872704726842131058965209038564023124635378013271222483203468646970524502482846660489511554210851 * 20088931411235779537941871731673152765865537627117349233418004068868462413380954560162793700470121943168672224583542197486938105752868369591345974319278651867136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) = N3.frac (83969413757288795928916888875160673638337475576211695105423784029859216897062345568935729199426967906464371299509295807893342641979134743819516081552982973139395) (1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160847476111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((83969413757288795928916888875160673638337475576211695105423784029859216897062345568935729199426967906464371299509295807893342641979134743819516081552982973139395 : Int) * 1160847476111 + (1 : Int) * 1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472) * (1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472 : Int) = (83969413758621311828290085909696069615289579324878469034978353681861138536189601856209775917727379604309897468498557887776716276793705129876463972617883237534147 : Int) * 1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472 * 1160847476111 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) + ((q11EdgeS000G012082F00LogUp - q11EdgeS000G012082F00LogDown) / q11EdgeS000G012082F00LogDown)) = N3.frac (83969413758621311828290085909696069615289579324878469034978353681861138536189601856209775917727379604309897468498557887776716276793705129876463972617883237534147) (1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G012082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (737594470341279518328439771336952573285887907642381616102784306193767359652678251806514317958926863491052513739076971629378430434689933995501346598903873536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((83969413758621311828290085909696069615289579324878469034978353681861138536189601856209775917727379604309897468498557887776716276793705129876463972617883237534147 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472) * (737594470341279518328439771336952573285887907642381616102784306193767359652678251806514317958926863491052513739076971629378430434689933995501346598903873536000000000000000000000 : Int) = (1573824319173635670424263358281369889811442689985421576979892558500631965168718656915959460606623041720474295810922013297468147515039941516550638566000086729141388776321134895519 : Int) * 1546847718665155024421524123338832762971646397288035890973186313302871605830333501132535114936199389623987761292932749206494234142970864458533640022584456193769472 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) + ((q11EdgeS000G012082F00LogUp - q11EdgeS000G012082F00LogDown) / q11EdgeS000G012082F00LogDown)) + ((q11EdgeS000G012082F00LogK : Rat) * L2.hi)) = N3.frac (1573824319173635670424263358281369889811442689985421576979892558500631965168718656915959460606623041720474295810922013297468147515039941516550638566000086729141388776321134895519) (737594470341279518328439771336952573285887907642381616102784306193767359652678251806514317958926863491052513739076971629378430434689933995501346598903873536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (245864823447093172776146590445650857761962635880793872034261435397922453217559417268838105986308954497017504579692323876459476811563311331833782199634624512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346056279688 : Int) * 245864823447093172776146590445650857761962635880793872034261435397922453217559417268838105986308954497017504579692323876459476811563311331833782199634624512000000000000000000000 ≤ (524608106391000092438187788743680067188501528801856979345738580012376677908878208071072019683337560433215731126839099206795841213938638866765528872324494202785208834802574685387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19139532167651455680223386198244351436861855291709995950396874140266605538868794746165486172036183394333221207951124617774278143131128462145802246707886593875171925671450509312 rfl
  have hInt114 : (524608106391000092438187788743680067188501528801856979345738580012376677908878208071072019683337560433215731126839099206795841213938638866765528872324494202785208834802574685387 : Int) * 1099511627776 < ((2346056279688 : Int)+1) * 245864823447093172776146590445650857761962635880793872034261435397922453217559417268838105986308954497017504579692323876459476811563311331833782199634624512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226725291279441717095923204247406506325100780589083876083864561257655847678690622522672619814272771102684283371741199258685198668432182869687979952926737918124828074328549490687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) + ((q11EdgeS000G012082F00LogK : Rat) * L2.lo))) = N3.frac (2346056279688) 1099511627776 := root129_rdn_cert (2346056279688 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (737594470341279518328439771336952573285887907642381616102784306193767359652678251806514317958926863491052513739076971629378430434689933995501346598903873536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346056279690 : Int)-1) * 737594470341279518328439771336952573285887907642381616102784306193767359652678251806514317958926863491052513739076971629378430434689933995501346598903873536000000000000000000000 < (1573824319173635670424263358281369889811442689985421576979892558500631965168718656915959460606623041720474295810922013297468147515039941516550638566000086729141388776321134895519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18446238485567642984485628007798968248766477048992595254266201432802323735742318783851739846833452203721838458159132662097900775578190220842935715922578002107793883771378335743 rfl
  have hInt118 : (1573824319173635670424263358281369889811442689985421576979892558500631965168718656915959460606623041720474295810922013297468147515039941516550638566000086729141388776321134895519 : Int) * 1099511627776 ≤ (2346056279690 : Int) * 737594470341279518328439771336952573285887907642381616102784306193767359652678251806514317958926863491052513739076971629378430434689933995501346598903873536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 719148231855711875343954143329153605037121430593389020848518104760965035916935933022662578112093411287330675280917838967280529659111743774658410882981295533892206116228621664256 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) + ((q11EdgeS000G012082F00LogUp - q11EdgeS000G012082F00LogDown) / q11EdgeS000G012082F00LogDown)) + ((q11EdgeS000G012082F00LogK : Rat) * L2.hi))) = N3.frac (2346056279690) 1099511627776 := root129_rup_cert (2346056279690 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G012082F00LogPositive.lo = N3.frac (293257034961) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G012082F00LogPositive.hi = N3.frac (1173028139845) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346056279688 : Int) * 137438953472 = (293257034961 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) + ((q11EdgeS000G012082F00LogK : Rat) * L2.lo))) = q11EdgeS000G012082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346056279690 : Int) * 549755813888 = (1173028139845 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082F00LogY * q11EdgeS000G012082F00LogP6) / ((1 : Rat) - (q11EdgeS000G012082F00LogY ^ 2))))) + ((q11EdgeS000G012082F00LogUp - q11EdgeS000G012082F00LogDown) / q11EdgeS000G012082F00LogDown)) + ((q11EdgeS000G012082F00LogK : Rat) * L2.hi))) = q11EdgeS000G012082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G012082F00LogValue : QI := ⟨((293257034961 : Rat) / 137438953472), ((1173028139845 : Rat) / 549755813888)⟩
theorem q11EdgeS000G012082F00LogValue_exact : logI q11EdgeS000G012082F00LogArgument = q11EdgeS000G012082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082F00LogArgument q11EdgeS000G012082F00LogK q11EdgeS000G012082F00LogPositive q11EdgeS000G012082F00LogValue q11EdgeS000G012082F00LogK_exact q11EdgeS000G012082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F00LogArgument = N3.frac (13199734260411054085876026173024879034338761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (13199734260411054085876026173024879034338761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13199734260411054085876026173024879034338760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F00LogPositive.lo = N3.frac (293257034961) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G012082F00LogPositive.hi = N3.frac (1173028139845) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G012082F00LogValue.lo = N3.frac (293257034961) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G012082F00LogValue.hi = N3.frac (1173028139845) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (293257034961 : Int) * 137438953472 = (293257034961 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G012082F00LogPositive.lo = q11EdgeS000G012082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1173028139845 : Int) * 549755813888 = (1173028139845 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G012082F00LogPositive.hi = q11EdgeS000G012082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082F00AtanMagnitude : Rat := ((3633040193547196313181 : Rat) / 27444716825000000000)
def q11EdgeS000G012082F00AtanReduced : Rat := ((27444716825000000000 : Rat) / 3633040193547196313181)
def q11EdgeS000G012082F00AtanRatio : Rat := ((27444716825000000000 : Rat) / 3633040193547196313181)
def q11EdgeS000G012082F00AtanDown : Rat := ((8305932129 : Rat) / 1099511627776)
def q11EdgeS000G012082F00AtanUp : Rat := ((4152966065 : Rat) / 549755813888)
def q11EdgeS000G012082F00AtanIndex : Nat := 0
theorem q11EdgeS000G012082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082F00AtanArgument = q11EdgeS000G012082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082F00AtanArgument = N3.frac (3633040193547196313181) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (3633040193547196313181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633040193547196313181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082F00AtanMagnitude = N3.frac (3633040193547196313181) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633040193547196313181 : Int) * 27444716825000000000 = (3633040193547196313181 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082F00AtanArgument = q11EdgeS000G012082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082F00AtanMagnitude = q11EdgeS000G012082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G012082F00AtanMagnitude = N3.frac (3633040193547196313181) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (3633040193547196313181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3605595476722196313180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (3633040193547196313181 : Int) = (27444716825000000000 : Int) * 1 * (3633040193547196313181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082F00AtanMagnitude) = N3.frac (27444716825000000000) (3633040193547196313181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082F00AtanReduced = N3.frac (27444716825000000000) (3633040193547196313181) := rfl
  have hInt14 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 3633040193547196313181 = (27444716825000000000 : Int) * 3633040193547196313181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082F00AtanMagnitude) = q11EdgeS000G012082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082F00AtanIndex_exact : atIdx q11EdgeS000G012082F00AtanReduced = q11EdgeS000G012082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G012082F00AtanReduced = N3.frac (27444716825000000000) (3633040193547196313181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633040193547196313181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633040193547196313180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 3633040193547196313181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3413482458947196313180 rfl
  have hBridge13 : q11EdgeS000G012082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082F00AtanIndex]
theorem q11EdgeS000G012082F00AtanRatio_exact : (q11EdgeS000G012082F00AtanReduced - (q11EdgeS000G012082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082F00AtanReduced * ((q11EdgeS000G012082F00AtanIndex : Rat) / 4)) = q11EdgeS000G012082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G012082F00AtanReduced = N3.frac (27444716825000000000) (3633040193547196313181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 3633040193547196313181) * (3633040193547196313181 : Int) = (27444716825000000000 : Int) * 3633040193547196313181 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082F00AtanReduced - ((q11EdgeS000G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (3633040193547196313181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633040193547196313181 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082F00AtanReduced * ((q11EdgeS000G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082F00AtanReduced * ((q11EdgeS000G012082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (3633040193547196313181 : Int) = (27444716825000000000 : Int) * 3633040193547196313181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F00AtanReduced - ((q11EdgeS000G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F00AtanReduced * ((q11EdgeS000G012082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (3633040193547196313181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082F00AtanRatio = N3.frac (27444716825000000000) (3633040193547196313181) := rfl
  have hInt35 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633040193547196313181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 3633040193547196313181 = (27444716825000000000 : Int) * 3633040193547196313181 := rfl
  have hBridge38 : ((q11EdgeS000G012082F00AtanReduced - ((q11EdgeS000G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F00AtanReduced * ((q11EdgeS000G012082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082F00AtanDown_exact : rdn q11EdgeS000G012082F00AtanRatio = q11EdgeS000G012082F00AtanDown := by
  have hBridge1 : q11EdgeS000G012082F00AtanRatio = N3.frac (27444716825000000000) (3633040193547196313181) := rfl
  have hInt2 : 0 < (3633040193547196313181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8305932129 : Int) * 3633040193547196313181 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 575088195679585907651 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((8305932129 : Int)+1) * 3633040193547196313181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3057951997867610405529 rfl
  have hBridge5 : (rdn q11EdgeS000G012082F00AtanRatio) = N3.frac (8305932129) 1099511627776 := root129_rdn_cert (8305932129 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8305932129 : Int) * 1099511627776 = (8305932129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082F00AtanRatio) = q11EdgeS000G012082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082F00AtanUp_exact : rup q11EdgeS000G012082F00AtanRatio = q11EdgeS000G012082F00AtanUp := by
  have hBridge1 : q11EdgeS000G012082F00AtanRatio = N3.frac (27444716825000000000) (3633040193547196313181) := rfl
  have hInt2 : 0 < (3633040193547196313181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8305932130 : Int)-1) * 3633040193547196313181 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575088195679585907650 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (8305932130 : Int) * 3633040193547196313181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3057951997867610405530 rfl
  have hBridge5 : (rup q11EdgeS000G012082F00AtanRatio) = N3.frac (8305932130) 1099511627776 := root129_rup_cert (8305932130 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F00AtanUp = N3.frac (4152966065) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8305932130 : Int) * 549755813888 = (4152966065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082F00AtanRatio) = q11EdgeS000G012082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082F00AtanH0 : Rat := ((90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207 : Rat) / (35 * 2 ^ 400))
def q11EdgeS000G012082F00AtanH1 : Rat := ((74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499 : Rat) / (105 * 2 ^ 320))
def q11EdgeS000G012082F00AtanH2 : Rat := ((12367425341732572773199068730299293436205995655422928334308161068329676407 : Rat) / (35 * 2 ^ 240))
def q11EdgeS000G012082F00AtanH3 : Rat := ((1461436772145782948177949394650697402819436201205 : Rat) / (7 * 2 ^ 160))
def q11EdgeS000G012082F00AtanH4 : Rat := ((1208869374471285175592197 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G012082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F00AtanP1 : Rat := ((68988508531554472641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G012082F00AtanP2 : Rat := ((4759414309408364259008976640651617514881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G012082F00AtanP3 : Rat := ((328344894689821376267147125457356551644966298274208924870721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G012082F00AtanP4 : Rat := ((22652024568601096876389772533964069528055398371766990348480168145379690256444161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G012082F00AtanP5 : Rat := ((1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G012082F00AtanP6 : Rat := ((107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G012082F00AtanH6_exact : hsum (-q11EdgeS000G012082F00AtanDown ^ 2) 6 0 = q11EdgeS000G012082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge8 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (-68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082F00AtanH5_exact : hsum (-q11EdgeS000G012082F00AtanDown ^ 2) 5 1 = q11EdgeS000G012082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge8 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (-68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-68988508531554472641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH6)) = q11EdgeS000G012082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F00AtanDown ^ 2) 5 0 q11EdgeS000G012082F00AtanH6 q11EdgeS000G012082F00AtanH5 q11EdgeS000G012082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1306912a83542335 : q11EdgeS000G012082F00AtanH4 = N3.frac (1208869374471285175592197) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanH4_exact : hsum (-q11EdgeS000G012082F00AtanDown ^ 2) 4 2 = q11EdgeS000G012082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge8 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (-68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F00AtanH4 = N3.frac (1208869374471285175592197) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1306912a83542335
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-68988508531554472641 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-6271682593777679331 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH5) = N3.frac (-6271682593777679331) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-6271682593777679331 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208869374471285175592197 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH5)) = N3.frac (1208869374471285175592197) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208869374471285175592197 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208869374471285175592197 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH5)) = q11EdgeS000G012082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F00AtanDown ^ 2) 4 1 q11EdgeS000G012082F00AtanH5 q11EdgeS000G012082F00AtanH4 q11EdgeS000G012082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_263f70da34b4fb42 : q11EdgeS000G012082F00AtanH3 = N3.frac (1461436772145782948177949394650697402819436201205) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanH3_exact : hsum (-q11EdgeS000G012082F00AtanDown ^ 2) 3 3 = q11EdgeS000G012082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge8 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (-68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F00AtanH3 = N3.frac (1461436772145782948177949394650697402819436201205) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_263f70da34b4fb42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F00AtanH4 = N3.frac (1208869374471285175592197) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1306912a83542335
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-68988508531554472641 : Int) * (1208869374471285175592197 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-9266455017138575105062580797945262356620253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH4) = N3.frac (-9266455017138575105062580797945262356620253) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-9266455017138575105062580797945262356620253 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461436772145782948177949394650697402819436201205 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH4)) = N3.frac (1461436772145782948177949394650697402819436201205) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461436772145782948177949394650697402819436201205 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461436772145782948177949394650697402819436201205 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH4)) = q11EdgeS000G012082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F00AtanDown ^ 2) 3 2 q11EdgeS000G012082F00AtanH4 q11EdgeS000G012082F00AtanH3 q11EdgeS000G012082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_521b97070b109d94 : q11EdgeS000G012082F00AtanH2 = N3.frac (12367425341732572773199068730299293436205995655422928334308161068329676407) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanH2_exact : hsum (-q11EdgeS000G012082F00AtanDown ^ 2) 2 4 = q11EdgeS000G012082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge8 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (-68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F00AtanH2 = N3.frac (12367425341732572773199068730299293436205995655422928334308161068329676407) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_521b97070b109d94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F00AtanH3 = N3.frac (1461436772145782948177949394650697402819436201205) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_263f70da34b4fb42
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-68988508531554472641 : Int) * (1461436772145782948177949394650697402819436201205 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-100822343223506776802754980227234917278324541280874508616468143732405 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH3) = N3.frac (-100822343223506776802754980227234917278324541280874508616468143732405) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-100822343223506776802754980227234917278324541280874508616468143732405 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12367425341732572773199068730299293436205995655422928334308161068329676407 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH3)) = N3.frac (12367425341732572773199068730299293436205995655422928334308161068329676407) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12367425341732572773199068730299293436205995655422928334308161068329676407 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12367425341732572773199068730299293436205995655422928334308161068329676407 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH3)) = q11EdgeS000G012082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F00AtanDown ^ 2) 2 3 q11EdgeS000G012082F00AtanH3 q11EdgeS000G012082F00AtanH2 q11EdgeS000G012082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4ce0a48cda79473 : q11EdgeS000G012082F00AtanH1 = N3.frac (74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanH1_exact : hsum (-q11EdgeS000G012082F00AtanDown ^ 2) 1 5 = q11EdgeS000G012082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge8 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (-68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F00AtanH1 = N3.frac (74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4ce0a48cda79473
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F00AtanH2 = N3.frac (12367425341732572773199068730299293436205995655422928334308161068329676407) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_521b97070b109d94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-68988508531554472641 : Int) * (12367425341732572773199068730299293436205995655422928334308161068329676407 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-853210228701480586076023068402788525064599201499500731235517066890861531700199065253064680887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH2) = N3.frac (-853210228701480586076023068402788525064599201499500731235517066890861531700199065253064680887) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-853210228701480586076023068402788525064599201499500731235517066890861531700199065253064680887 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH2)) = N3.frac (74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH2)) = q11EdgeS000G012082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F00AtanDown ^ 2) 1 4 q11EdgeS000G012082F00AtanH2 q11EdgeS000G012082F00AtanH1 q11EdgeS000G012082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_22713dc9b2b62712 : q11EdgeS000G012082F00AtanH0 = N3.frac (90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanH0_exact : hsum (-q11EdgeS000G012082F00AtanDown ^ 2) 0 6 = q11EdgeS000G012082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge8 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (-68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F00AtanH0 = N3.frac (90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_22713dc9b2b62712
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F00AtanH1 = N3.frac (74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4ce0a48cda79473
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-68988508531554472641 : Int) * (74756986626545748442067531646729115645519464484878348445952749722577017817727318653607913848737499 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-1719124336559584993755126122711492964243172706435049019850212689695152714640903140787161440491484845837104641528754953 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH1) = N3.frac (-1719124336559584993755126122711492964243172706435049019850212689695152714640903140787161440491484845837104641528754953) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-1719124336559584993755126122711492964243172706435049019850212689695152714640903140787161440491484845837104641528754953 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH1)) = N3.frac (90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F00AtanDown ^ 2)) * q11EdgeS000G012082F00AtanH1)) = q11EdgeS000G012082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F00AtanDown ^ 2) 0 5 q11EdgeS000G012082F00AtanH1 q11EdgeS000G012082F00AtanH0 q11EdgeS000G012082F00AtanH1_exact hBridge33
theorem q11EdgeS000G012082F00AtanP0_exact : (q11EdgeS000G012082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2893c85fc7b82a59 : q11EdgeS000G012082F00AtanP1 = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanP1_exact : (q11EdgeS000G012082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G012082F00AtanP1 = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2893c85fc7b82a59
  have hBridge2 : q11EdgeS000G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge10 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (68988508531554472641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F00AtanP0 * (q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68988508531554472641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (68988508531554472641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F00AtanP0 * (q11EdgeS000G012082F00AtanDown ^ 2)) = q11EdgeS000G012082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00AtanDown ^ 2) 0 q11EdgeS000G012082F00AtanP0 q11EdgeS000G012082F00AtanP1 q11EdgeS000G012082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_627b6197781ccfcd : q11EdgeS000G012082F00AtanP2 = N3.frac (4759414309408364259008976640651617514881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanP2_exact : (q11EdgeS000G012082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G012082F00AtanP2 = N3.frac (4759414309408364259008976640651617514881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_627b6197781ccfcd
  have hBridge2 : q11EdgeS000G012082F00AtanP1 = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2893c85fc7b82a59
  have hBridge3 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge10 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68988508531554472641 : Int) * (68988508531554472641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4759414309408364259008976640651617514881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F00AtanP1 * (q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (4759414309408364259008976640651617514881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4759414309408364259008976640651617514881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4759414309408364259008976640651617514881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F00AtanP1 * (q11EdgeS000G012082F00AtanDown ^ 2)) = q11EdgeS000G012082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00AtanDown ^ 2) 1 q11EdgeS000G012082F00AtanP1 q11EdgeS000G012082F00AtanP2 q11EdgeS000G012082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4c1af915f3492d3a : q11EdgeS000G012082F00AtanP3 = N3.frac (328344894689821376267147125457356551644966298274208924870721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanP3_exact : (q11EdgeS000G012082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G012082F00AtanP3 = N3.frac (328344894689821376267147125457356551644966298274208924870721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c1af915f3492d3a
  have hBridge2 : q11EdgeS000G012082F00AtanP2 = N3.frac (4759414309408364259008976640651617514881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_627b6197781ccfcd
  have hBridge3 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge10 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4759414309408364259008976640651617514881 : Int) * (68988508531554472641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (328344894689821376267147125457356551644966298274208924870721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F00AtanP2 * (q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (328344894689821376267147125457356551644966298274208924870721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328344894689821376267147125457356551644966298274208924870721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (328344894689821376267147125457356551644966298274208924870721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F00AtanP2 * (q11EdgeS000G012082F00AtanDown ^ 2)) = q11EdgeS000G012082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00AtanDown ^ 2) 2 q11EdgeS000G012082F00AtanP2 q11EdgeS000G012082F00AtanP3 q11EdgeS000G012082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e786016ddf1e1c83 : q11EdgeS000G012082F00AtanP4 = N3.frac (22652024568601096876389772533964069528055398371766990348480168145379690256444161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanP4_exact : (q11EdgeS000G012082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G012082F00AtanP4 = N3.frac (22652024568601096876389772533964069528055398371766990348480168145379690256444161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e786016ddf1e1c83
  have hBridge2 : q11EdgeS000G012082F00AtanP3 = N3.frac (328344894689821376267147125457356551644966298274208924870721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c1af915f3492d3a
  have hBridge3 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge10 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328344894689821376267147125457356551644966298274208924870721 : Int) * (68988508531554472641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22652024568601096876389772533964069528055398371766990348480168145379690256444161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F00AtanP3 * (q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (22652024568601096876389772533964069528055398371766990348480168145379690256444161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22652024568601096876389772533964069528055398371766990348480168145379690256444161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22652024568601096876389772533964069528055398371766990348480168145379690256444161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F00AtanP3 * (q11EdgeS000G012082F00AtanDown ^ 2)) = q11EdgeS000G012082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00AtanDown ^ 2) 3 q11EdgeS000G012082F00AtanP3 q11EdgeS000G012082F00AtanP4 q11EdgeS000G012082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2b500b65e8ea5bb2 : q11EdgeS000G012082F00AtanP5 = N3.frac (1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanP5_exact : (q11EdgeS000G012082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G012082F00AtanP5 = N3.frac (1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b500b65e8ea5bb2
  have hBridge2 : q11EdgeS000G012082F00AtanP4 = N3.frac (22652024568601096876389772533964069528055398371766990348480168145379690256444161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e786016ddf1e1c83
  have hBridge3 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge10 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22652024568601096876389772533964069528055398371766990348480168145379690256444161 : Int) * (68988508531554472641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F00AtanP4 * (q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F00AtanP4 * (q11EdgeS000G012082F00AtanDown ^ 2)) = q11EdgeS000G012082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00AtanDown ^ 2) 4 q11EdgeS000G012082F00AtanP4 q11EdgeS000G012082F00AtanP5 q11EdgeS000G012082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8498ddca72b1287e : q11EdgeS000G012082F00AtanP6 = N3.frac (107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanP6_exact : (q11EdgeS000G012082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G012082F00AtanP6 = N3.frac (107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8498ddca72b1287e
  have hBridge2 : q11EdgeS000G012082F00AtanP5 = N3.frac (1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b500b65e8ea5bb2
  have hBridge3 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8305932129 : Int) * (8305932129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68988508531554472641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F00AtanDown ^ 2) = (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanDown) := pow_two q11EdgeS000G012082F00AtanDown
  have hBridge10 : (q11EdgeS000G012082F00AtanDown ^ 2) = N3.frac (68988508531554472641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1562729390207918294479322410801078385606023314241579023529819485956984518658528327677890052218699201 : Int) * (68988508531554472641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F00AtanP5 * (q11EdgeS000G012082F00AtanDown ^ 2)) = N3.frac (107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F00AtanP5 * (q11EdgeS000G012082F00AtanDown ^ 2)) = q11EdgeS000G012082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F00AtanDown ^ 2) 5 q11EdgeS000G012082F00AtanP5 q11EdgeS000G012082F00AtanP6 q11EdgeS000G012082F00AtanP5_exact hBridge19
def q11EdgeS000G012082F00AtanSeries : QI := ⟨((11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Rat) / (455 * 2 ^ 520)), ((11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS000G012082F00AtanShifted : QI := ⟨((11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Rat) / (455 * 2 ^ 520)), ((11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS000G012082F00AtanPositive : QI := ⟨((46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993 : Rat) / (8678436279296875 * 2 ^ 520)), ((46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS000G012082F00AtanValue : QI := ⟨((859401526019 : Rat) / 549755813888), ((214850381505 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_96c8e5d0a8e8fd31 : q11EdgeS000G012082F00AtanSeries.lo = N3.frac (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c62bdfd4c0bb906c : q11EdgeS000G012082F00AtanSeries.hi = N3.frac (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanSeries_exact : atser q11EdgeS000G012082F00AtanRatio = q11EdgeS000G012082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082F00AtanRatio q11EdgeS000G012082F00AtanDown q11EdgeS000G012082F00AtanUp q11EdgeS000G012082F00AtanH0 q11EdgeS000G012082F00AtanP6 q11EdgeS000G012082F00AtanSeries
    q11EdgeS000G012082F00AtanDown_exact q11EdgeS000G012082F00AtanUp_exact q11EdgeS000G012082F00AtanH0_exact q11EdgeS000G012082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F00AtanDown = N3.frac (8305932129) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082F00AtanUp = N3.frac (4152966065) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G012082F00AtanH0 = N3.frac (90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_22713dc9b2b62712
  have hBridge7 : q11EdgeS000G012082F00AtanP6 = N3.frac (107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8498ddca72b1287e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8305932129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8305932129 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (8305932129 : Int) * (90377026608705241052963415893982704108575459576316387900053227266232971617874800908896800203364332615410773914404633513207 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (750665449032732772752498626735420199825717214115867013728278941160743275760051419568684334754417544162982947588408541403816167127703 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanH0) = N3.frac (750665449032732772752498626735420199825717214115867013728278941160743275760051419568684334754417544162982947588408541403816167127703) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8305932129 : Int) * (107810369868869889814594608336501848366388207877655056392252702573020241317140641828367989266590638400472713786563059841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (895465614933219934731731210492321945814269979497746034067718548988329790923371735373922985684502329781107482227635367217911531489 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanP6) = N3.frac (895465614933219934731731210492321945814269979497746034067718548988329790923371735373922985684502329781107482227635367217911531489) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (895465614933219934731731210492321945814269979497746034067718548988329790923371735373922985684502329781107482227635367217911531489 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (895465614933219934731731210492321945814269979497746034067718548988329790923371735373922985684502329781107482227635367217911531489 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanP6) / (13 : Rat)) = N3.frac (895465614933219934731731210492321945814269979497746034067718548988329790923371735373922985684502329781107482227635367217911531489) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((750665449032732772752498626735420199825717214115867013728278941160743275760051419568684334754417544162982947588408541403816167127703 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (895465614933219934731731210492321945814269979497746034067718548988329790923371735373922985684502329781107482227635367217911531489 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanH0) - ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanP6) / (13 : Rat))) = N3.frac (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((750665449032732772752498626735420199825717214115867013728278941160743275760051419568684334754417544162982947588408541403816167127703 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (895465614933219934731731210492321945814269979497746034067718548988329790923371735373922985684502329781107482227635367217911531489 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (11797484961967641436856003131238289087578855994536088877218986425123994415621073875539133290714503279734018418633863643208669083811588005187134182210535920579 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanH0) + ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanP6) / (13 : Rat))) = N3.frac (11797484961967641436856003131238289087578855994536088877218986425123994415621073875539133290714503279734018418633863643208669083811588005187134182210535920579) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4152966065 : Int) * 1099511627776 - (8305932129 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G012082F00AtanUp - q11EdgeS000G012082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((11797484961967641436856003131238289087578855994536088877218986425123994415621073875539133290714503279734018418633863643208669083811588005187134182210535920579 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanH0) + ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F00AtanUp - q11EdgeS000G012082F00AtanDown)) = N3.frac (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082F00AtanSeries.lo = N3.frac (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96c8e5d0a8e8fd31
  have hBridge52 : q11EdgeS000G012082F00AtanSeries.hi = N3.frac (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c62bdfd4c0bb906c
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanH0) - ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanP6) / (13 : Rat))) = q11EdgeS000G012082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanH0) + ((q11EdgeS000G012082F00AtanDown * q11EdgeS000G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F00AtanUp - q11EdgeS000G012082F00AtanDown)) = q11EdgeS000G012082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_774dff98aad9f2b3 : q11EdgeS000G012082F00AtanShifted.lo = N3.frac (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41a85ffb32b4e92f : q11EdgeS000G012082F00AtanShifted.hi = N3.frac (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanShifted_exact : atanS q11EdgeS000G012082F00AtanReduced = q11EdgeS000G012082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082F00AtanReduced q11EdgeS000G012082F00AtanRatio q11EdgeS000G012082F00AtanIndex q11EdgeS000G012082F00AtanSeries q11EdgeS000G012082F00AtanShifted
    q11EdgeS000G012082F00AtanIndex_exact q11EdgeS000G012082F00AtanRatio_exact q11EdgeS000G012082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F00AtanSeries.lo = N3.frac (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96c8e5d0a8e8fd31
  have hBridge5 : q11EdgeS000G012082F00AtanSeries.hi = N3.frac (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c62bdfd4c0bb906c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082F00AtanSeries.lo) = N3.frac (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082F00AtanSeries.hi) = N3.frac (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082F00AtanShifted.lo = N3.frac (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774dff98aad9f2b3
  have hBridge17 : q11EdgeS000G012082F00AtanShifted.hi = N3.frac (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41a85ffb32b4e92f
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082F00AtanSeries.lo) = q11EdgeS000G012082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082F00AtanSeries.hi) = q11EdgeS000G012082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a6c87e6ebafb07df : q11EdgeS000G012082F00AtanPositive.lo = N3.frac (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c91db65d482458f3 : q11EdgeS000G012082F00AtanPositive.hi = N3.frac (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F00AtanPositive_exact : atanP q11EdgeS000G012082F00AtanMagnitude = q11EdgeS000G012082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082F00AtanMagnitude q11EdgeS000G012082F00AtanReduced q11EdgeS000G012082F00AtanShifted q11EdgeS000G012082F00AtanPositive
    q11EdgeS000G012082F00AtanReduced_exact q11EdgeS000G012082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F00AtanMagnitude = N3.frac (3633040193547196313181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (3633040193547196313181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3605595476722196313180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082F00AtanShifted.lo = N3.frac (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774dff98aad9f2b3
  have hBridge24 : q11EdgeS000G012082F00AtanShifted.hi = N3.frac (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41a85ffb32b4e92f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (11797484963388037027249779596516915827134746663651701032131548298764910832250618016702126647869242556627907265511584896868909097229016834121210352024897950659 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F00AtanShifted.hi) = N3.frac (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (11797484961967641436856003068555696042253460563314904142756450218125095850778851490798834861531417915097996942459254645293505999134064249252658476956728716349 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F00AtanShifted.lo) = N3.frac (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082F00AtanPositive.lo = N3.frac (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6c87e6ebafb07df
  have hBridge46 : q11EdgeS000G012082F00AtanPositive.hi = N3.frac (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c91db65d482458f3
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F00AtanShifted.hi) = q11EdgeS000G012082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F00AtanShifted.lo) = q11EdgeS000G012082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082F00AtanValue_exact : atanI q11EdgeS000G012082F00AtanArgument = q11EdgeS000G012082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082F00AtanArgument q11EdgeS000G012082F00AtanMagnitude q11EdgeS000G012082F00AtanPositive q11EdgeS000G012082F00AtanValue
    q11EdgeS000G012082F00AtanMagnitude_exact q11EdgeS000G012082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F00AtanArgument = N3.frac (3633040193547196313181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (3633040193547196313181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633040193547196313181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F00AtanPositive.lo = N3.frac (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6c87e6ebafb07df
  have hBridge10 : q11EdgeS000G012082F00AtanPositive.hi = N3.frac (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c91db65d482458f3
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1718803052038 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21749849226053671187898172211239474673365865417439323297694792957320279892275973303924405826953478421169330813648475646868748113510488369076243420800533782627401502522605568 rfl
  have hInt13 : (46565633313582935645890597591837624030998698052168050404068218410020488368770515753467387452561834273987350767441875025903910453425198901813775384924535373646658585660249993 : Int) * 1099511627776 < ((1718803052038 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8038005305801219829221854029891677611805577201552566286603158492354537655006565145513352013212249408903738011912320999315128921057068707709046180262787817372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS000G012082F00AtanPositive.lo) = N3.frac (1718803052038) 1099511627776 := root129_rdn_cert (1718803052038 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1718803052040 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21749849389814134623819774247445513146899305162772065719686099632747746321375724553948222692738176503376294105863397727505291694050245195740558789133973335210893466849509375 rfl
  have hInt17 : (46565633313610027541913441598688053343431429647384646657921426584431362256493636799738270004850894073197314030272699588126621590287052731405255223036753217973570568333535351 : Int) * 1099511627776 ≤ (1718803052040 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8038005142040756393300251993685639138272137456219823864611851816927071225906813895489535147427551326696774719697398918678585340517311881044730811929348264789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS000G012082F00AtanPositive.hi) = N3.frac (1718803052040) 1099511627776 := root129_rup_cert (1718803052040 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082F00AtanValue.lo = N3.frac (859401526019) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082F00AtanValue.hi = N3.frac (214850381505) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718803052038 : Int) * 549755813888 = (859401526019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082F00AtanPositive.lo) = q11EdgeS000G012082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718803052040 : Int) * 137438953472 = (214850381505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082F00AtanPositive.hi) = q11EdgeS000G012082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082F00 : EV := ⟨⟨((62846324201 : Rat) / 274877906944), ((31423162101 : Rat) / 137438953472)⟩, ⟨((293257034961 : Rat) / 274877906944), ((1173028139845 : Rat) / 1099511627776)⟩, ⟨((859401526019 : Rat) / 549755813888), ((214850381505 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G012082F00AtU_exact : edge q11EdgeS000G012082F00U q11EdgeS000G012082Y = q11EdgeS000G012082F00 := by
  refine q11Edge082_exact q11EdgeS000G012082F00U q11EdgeS000G012082Y q11EdgeS000G012082F00LogArgument q11EdgeS000G012082F00AtanArgument q11EdgeS000G012082F00LogValue q11EdgeS000G012082F00AtanValue q11EdgeS000G012082F00
    q11EdgeS000G012082F00LogArgument_exact q11EdgeS000G012082F00AtanArgument_exact q11EdgeS000G012082F00LogValue_exact q11EdgeS000G012082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F00U = N3.frac (3633040193547196313181) (1250114904365912845000) := rfl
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
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (3633040193547196313181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633040193547196313181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082F00LogValue.lo = N3.frac (293257034961) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G012082F00LogValue.hi = N3.frac (1173028139845) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (293257034961 : Int) * (274877906944 : Int) = (293257034961 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.lo) = N3.frac (293257034961) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1173028139845 : Int) * (1099511627776 : Int) = (1173028139845 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.hi) = N3.frac (1173028139845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082F00AtanValue.lo = N3.frac (859401526019) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082F00AtanValue.hi = N3.frac (214850381505) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((293257034961 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18379128017 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.lo) - (1 : Rat)) = N3.frac (18379128017) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633040193547196313181 : Int) * (18379128017 : Int) * (343628968351600850333524295680000 : Int) = (66772110808110378371384023492077 : Int) * 1250114904365912845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.lo) - (1 : Rat))) = N3.frac (66772110808110378371384023492077) (343628968351600850333524295680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (859401526019 : Int) * (2147681052197505314584526848 : Int) = (73706348501763514280234375 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082F00AtanValue.lo) = N3.frac (73706348501763514280234375) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((66772110808110378371384023492077 : Int) * 2147681052197505314584526848 + (73706348501763514280234375 : Int) * 343628968351600850333524295680000) * (343628968351600850333524295680000 : Int) = (78565126568392540656221523492077 : Int) * 343628968351600850333524295680000 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F00AtanValue.lo)) = N3.frac (78565126568392540656221523492077) (343628968351600850333524295680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1173028139845 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73516512069 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.hi) - (1 : Rat)) = N3.frac (73516512069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (105731990262031030871853629440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633040193547196313181 : Int) * (73516512069 : Int) * (105731990262031030871853629440000 : Int) = (20545264864313427206083330021653 : Int) * 1250114904365912845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.hi) - (1 : Rat))) = N3.frac (20545264864313427206083330021653) (105731990262031030871853629440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (18514491829288838918832128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (214850381505 : Int) * (18514491829288838918832128 : Int) = (635399556050424819140625 : Int) * 250022980873182569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082F00AtanValue.hi) = N3.frac (635399556050424819140625) (18514491829288838918832128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (105731990262031030871853629440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18514491829288838918832128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((20545264864313427206083330021653 : Int) * 18514491829288838918832128 + (635399556050424819140625 : Int) * 105731990262031030871853629440000) * (1374515873406403401334097182720000 : Int) = (314260506277258092252083290281489 : Int) * 105731990262031030871853629440000 * 18514491829288838918832128 := rfl
  have hBridge77 : ((q11EdgeS000G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F00AtanValue.hi)) = N3.frac (314260506277258092252083290281489) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343628968351600850333524295680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (251385296804 : Int) * 343628968351600850333524295680000 ≤ (78565126568392540656221523492077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121244979026599055558351102410752 rfl
  have hInt80 : (78565126568392540656221523492077 : Int) * 1099511627776 < ((251385296804 : Int)+1) * 343628968351600850333524295680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222383989325001794775173193269247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F00AtanValue.lo))) = N3.frac (251385296804) 1099511627776 := root129_rdn_cert (251385296804 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374515873406403401334097182720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((251385296808 : Int)-1) * 1374515873406403401334097182720000 < (314260506277258092252083290281489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416353803410112177080180055998463 rfl
  have hInt84 : (314260506277258092252083290281489 : Int) * 1099511627776 ≤ (251385296808 : Int) * 1374515873406403401334097182720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 958162069996291224253917126721536 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F00AtanValue.hi))) = N3.frac (251385296808) 1099511627776 := root129_rup_cert (251385296808 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082F00.g.lo = N3.frac (62846324201) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (251385296804 : Int) * 274877906944 = (62846324201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F00AtanValue.lo))) = q11EdgeS000G012082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082F00.g.hi = N3.frac (31423162101) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (251385296808 : Int) * 137438953472 = (31423162101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F00AtanValue.hi))) = q11EdgeS000G012082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082F00.l.lo = N3.frac (293257034961) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (293257034961 : Int) * 274877906944 = (293257034961 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.lo) = q11EdgeS000G012082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082F00.l.hi = N3.frac (1173028139845) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1173028139845 : Int) * 1099511627776 = (1173028139845 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F00LogValue.hi) = q11EdgeS000G012082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082F00.a.lo = N3.frac (859401526019) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (859401526019 : Int) * 549755813888 = (859401526019 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082F00AtanValue.lo = q11EdgeS000G012082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082F00.a.hi = N3.frac (214850381505) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214850381505 : Int) * 137438953472 = (214850381505 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G012082F00AtanValue.hi = q11EdgeS000G012082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082F00_exact : edge (q11EdgeS000G012082X + frequencyEdge 0) q11EdgeS000G012082Y = q11EdgeS000G012082F00 := by
  rw [q11EdgeS000G012082F00U_exact]
  exact q11EdgeS000G012082F00AtU_exact

end Li2Lean.P0.Q11Data
end
