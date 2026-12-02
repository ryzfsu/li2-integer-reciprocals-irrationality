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
def q11EdgeS000G012082E0U : Rat := ((3007982741364239890681 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082E0LogArgument : Rat := ((9048713384826732128717645171205306830643761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082E0AtanArgument : Rat := ((3007982741364239890681 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082E0U_exact : q11EdgeS000G012082X = q11EdgeS000G012082E0U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082E0U = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007982741364239890681 : Int) * 1250114904365912845000 = (3007982741364239890681 : Int) * 1250114904365912845000 := rfl
  have hBridge6 : q11EdgeS000G012082X = q11EdgeS000G012082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G012082E0LogArgument_exact : q11EdgeS000G012082E0U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082E0LogArgument := by
  have hBridge1 : q11EdgeS000G012082E0U = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007982741364239890681 : Int) * (3007982741364239890681 : Int) * (1562787274117795418332975970135994025000000 : Int) = (9047960172345127690637020171205306830643761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082E0U * q11EdgeS000G012082E0U) = N3.frac (9047960172345127690637020171205306830643761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0U ^ 2) = (q11EdgeS000G012082E0U * q11EdgeS000G012082E0U) := pow_two q11EdgeS000G012082E0U
  have hBridge8 : (q11EdgeS000G012082E0U ^ 2) = N3.frac (9047960172345127690637020171205306830643761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9047960172345127690637020171205306830643761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (9048713384826732128717645171205306830643761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082E0U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (9048713384826732128717645171205306830643761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082E0LogArgument = N3.frac (9048713384826732128717645171205306830643761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9048713384826732128717645171205306830643761 : Int) * 1562787274117795418332975970135994025000000 = (9048713384826732128717645171205306830643761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082E0U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082E0AtanArgument_exact : q11EdgeS000G012082E0U / q11EdgeS000G012082Y = q11EdgeS000G012082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G012082E0U = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007982741364239890681 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (3007982741364239890681 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082E0U / q11EdgeS000G012082Y) = N3.frac (3007982741364239890681) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082E0AtanArgument = N3.frac (3007982741364239890681) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007982741364239890681 : Int) * 27444716825000000000 = (3007982741364239890681 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082E0U / q11EdgeS000G012082Y) = q11EdgeS000G012082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082E0LogK : Int := 3
def q11EdgeS000G012082E0LogDown : Rat := ((99473367111 : Rat) / 137438953472)
def q11EdgeS000G012082E0LogUp : Rat := ((795786936889 : Rat) / 1099511627776)
def q11EdgeS000G012082E0LogY : Rat := ((-37965586361 : Rat) / 236912320583)
theorem q11EdgeS000G012082E0LogK_exact : logRed q11EdgeS000G012082E0LogArgument = q11EdgeS000G012082E0LogK := by
  have hBridge1 : q11EdgeS000G012082E0LogArgument = N3.frac (9048713384826732128717645171205306830643761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (313447481524076946451876208164753569077841 : Int) * 9048713384826732128717645171205306830643761 + (-1814896031264558691314798817023419366067726 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082E0LogArgument.num = (9048713384826732128717645171205306830643761 : Int) ∧ q11EdgeS000G012082E0LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (313447481524076946451876208164753569077841) (-1814896031264558691314798817023419366067726) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9048713384826732128717645171205306830643761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9048713384826732128717645171205306830643761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9048713384826732128717645171205306830643761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9048713384826732128717645171205306830643761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (9048713384826732128717645171205306830643761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082E0LogArgument / pow2z (2 : Int)) = N3.frac (9048713384826732128717645171205306830643761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6251149096471181673331903880543976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251149096471181673331903880543976099999999 rfl
  have hInt41 : (4 : Int) * 6251149096471181673331903880543976100000000 < (9048713384826732128717645171205306830643761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141543768595469692825319991440016091931282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G012082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G012082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9048713384826732128717645171205306830643761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G012082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G012082E0LogDown_exact : rdn (q11EdgeS000G012082E0LogArgument / pow2z q11EdgeS000G012082E0LogK) = q11EdgeS000G012082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G012082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogArgument = N3.frac (9048713384826732128717645171205306830643761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12502298192942363346663807761087952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048713384826732128717645171205306830643761 : Int) * 1 * (12502298192942363346663807761087952200000000 : Int) = (9048713384826732128717645171205306830643761 : Int) * 1562787274117795418332975970135994025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E0LogArgument / pow2z q11EdgeS000G012082E0LogK) = N3.frac (9048713384826732128717645171205306830643761) (12502298192942363346663807761087952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12502298192942363346663807761087952200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795786936888 : Int) * 12502298192942363346663807761087952200000000 ≤ (9048713384826732128717645171205306830643761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7337994991939545558870317652092461488705536 rfl
  have hInt18 : (9048713384826732128717645171205306830643761 : Int) * 1099511627776 < ((795786936888 : Int)+1) * 12502298192942363346663807761087952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5164303201002817787793490108995490711294463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082E0LogArgument / pow2z q11EdgeS000G012082E0LogK)) = N3.frac (795786936888) 1099511627776 := root129_rdn_cert (795786936888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082E0LogDown = N3.frac (99473367111) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795786936888 : Int) * 137438953472 = (99473367111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082E0LogArgument / pow2z q11EdgeS000G012082E0LogK)) = q11EdgeS000G012082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082E0LogUp_exact : rup (q11EdgeS000G012082E0LogArgument / pow2z q11EdgeS000G012082E0LogK) = q11EdgeS000G012082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G012082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogArgument = N3.frac (9048713384826732128717645171205306830643761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12502298192942363346663807761087952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048713384826732128717645171205306830643761 : Int) * 1 * (12502298192942363346663807761087952200000000 : Int) = (9048713384826732128717645171205306830643761 : Int) * 1562787274117795418332975970135994025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E0LogArgument / pow2z q11EdgeS000G012082E0LogK) = N3.frac (9048713384826732128717645171205306830643761) (12502298192942363346663807761087952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12502298192942363346663807761087952200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795786936889 : Int)-1) * 12502298192942363346663807761087952200000000 < (9048713384826732128717645171205306830643761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7337994991939545558870317652092461488705535 rfl
  have hInt18 : (9048713384826732128717645171205306830643761 : Int) * 1099511627776 ≤ (795786936889 : Int) * 12502298192942363346663807761087952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5164303201002817787793490108995490711294464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082E0LogArgument / pow2z q11EdgeS000G012082E0LogK)) = N3.frac (795786936889) 1099511627776 := root129_rup_cert (795786936889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082E0LogUp = N3.frac (795786936889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795786936889 : Int) * 1099511627776 = (795786936889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082E0LogArgument / pow2z q11EdgeS000G012082E0LogK)) = q11EdgeS000G012082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082E0LogY_exact : logCoordinate q11EdgeS000G012082E0LogDown = q11EdgeS000G012082E0LogY := by
  have hBridge1 : q11EdgeS000G012082E0LogDown = N3.frac (99473367111) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((99473367111 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-37965586361 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082E0LogDown - (1 : Rat)) = N3.frac (-37965586361) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((99473367111 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (236912320583 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082E0LogDown + (1 : Rat)) = N3.frac (236912320583) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-37965586361 : Int) * 137438953472 * (236912320583 : Int) = (-37965586361 : Int) * 137438953472 * (236912320583 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082E0LogDown - (1 : Rat)) / (q11EdgeS000G012082E0LogDown + (1 : Rat))) = N3.frac (-37965586361) (236912320583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082E0LogDown = ((q11EdgeS000G012082E0LogDown - (1 : Rat)) / (q11EdgeS000G012082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082E0LogDown = N3.frac (-37965586361) (236912320583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt23 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-37965586361 : Int) * 236912320583 = (-37965586361 : Int) * 236912320583 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082E0LogDown = q11EdgeS000G012082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082E0LogH0 : Rat := ((1946880906387516340321401261401282930565547780659886496623593060448817792946394402670647128288251486123189472179620012 : Rat) / 1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785)
def q11EdgeS000G012082E0LogH1 : Rat := ((11642526175755432490851212363478787795074234886920853327143201300045386724416786740011625636387 : Rat) / 34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065)
def q11EdgeS000G012082E0LogH2 : Rat := ((124828232566491912861418833956555243160833107098258298595022415537290592 : Rat) / 612673532553195531149865862893866944253279596499204633508351469761858585)
def q11EdgeS000G012082E0LogH3 : Rat := ((318239036213252558079099038229496782931364485775 : Rat) / 2183151232669487387155591431434576354971449378453)
def q11EdgeS000G012082E0LogH4 : Rat := ((630374395813854763059668 : Rat) / 5556617316758194380529011)
def q11EdgeS000G012082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082E0LogP1 : Rat := ((1441385747734549222321 : Rat) / 56127447644022165459889)
def q11EdgeS000G012082E0LogP2 : Rat := ((2077592873772285568586409877586385884627041 : Rat) / 3150290379032449332114850550410644090867892321)
def q11EdgeS000G012082E0LogP3 : Rat := ((2994612757850236771903326017500910058213835868234431595677382161 : Rat) / 176817758312610542900394188425358425469921961471631928862439096612369)
def q11EdgeS000G012082E0LogP4 : Rat := ((4316392149149384116028180692107389906586982817841219731989783013057751438571668415681 : Rat) / 9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041)
def q11EdgeS000G012082E0LogP5 : Rat := ((6221586125417222935061363844028797363434089247870824494972290342835332969585056399836402736468956711615601 : Rat) / 557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449)
def q11EdgeS000G012082E0LogP6 : Rat := ((8967705569479400816947301093773049473250055458646361983155954397955565956132997105885118760660904973782145082314400182041029921 : Rat) / 31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161)
theorem q11EdgeS000G012082E0LogH6_exact : hsum (q11EdgeS000G012082E0LogY ^ 2) 6 0 = q11EdgeS000G012082E0LogH6 := by
  have hBridge1 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt2 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge6 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge8 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082E0LogH5_exact : hsum (q11EdgeS000G012082E0LogY ^ 2) 5 1 = q11EdgeS000G012082E0LogH5 := by
  have hBridge1 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt2 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge6 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge8 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1441385747734549222321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56127447644022165459889 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH6)) = q11EdgeS000G012082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 5 0 q11EdgeS000G012082E0LogH6 q11EdgeS000G012082E0LogH5 q11EdgeS000G012082E0LogH6_exact hBridge32
theorem q11EdgeS000G012082E0LogH4_exact : hsum (q11EdgeS000G012082E0LogY ^ 2) 4 2 = q11EdgeS000G012082E0LogH4 := by
  have hBridge1 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt2 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge6 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge8 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogH4 = N3.frac (630374395813854763059668) (5556617316758194380529011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (617401924084243820058779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1441385747734549222321 : Int) * (1 : Int) * (617401924084243820058779 : Int) = (1441385747734549222321 : Int) * 56127447644022165459889 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH5) = N3.frac (1441385747734549222321) (617401924084243820058779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (617401924084243820058779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5556617316758194380529011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 617401924084243820058779 + (1441385747734549222321 : Int) * 9) * (5556617316758194380529011 : Int) = (630374395813854763059668 : Int) * 9 * 617401924084243820058779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH5)) = N3.frac (630374395813854763059668) (5556617316758194380529011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5556617316758194380529011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5556617316758194380529011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (630374395813854763059668 : Int) * 5556617316758194380529011 = (630374395813854763059668 : Int) * 5556617316758194380529011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH5)) = q11EdgeS000G012082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 4 1 q11EdgeS000G012082E0LogH5 q11EdgeS000G012082E0LogH4 q11EdgeS000G012082E0LogH5_exact hBridge32
theorem q11EdgeS000G012082E0LogH3_exact : hsum (q11EdgeS000G012082E0LogY ^ 2) 3 3 = q11EdgeS000G012082E0LogH3 := by
  have hBridge1 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt2 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge6 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge8 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogH3 = N3.frac (318239036213252558079099038229496782931364485775) (2183151232669487387155591431434576354971449378453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E0LogH4 = N3.frac (630374395813854763059668) (5556617316758194380529011) := rfl
  have hInt19 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5556617316758194380529011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311878747524212483879370204490653764995921339779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1441385747734549222321 : Int) * (630374395813854763059668 : Int) * (311878747524212483879370204490653764995921339779 : Int) = (908612669862867742818404819834716847920449428 : Int) * 56127447644022165459889 * 5556617316758194380529011 := rfl
  have hBridge23 : ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH4) = N3.frac (908612669862867742818404819834716847920449428) (311878747524212483879370204490653764995921339779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311878747524212483879370204490653764995921339779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2183151232669487387155591431434576354971449378453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 311878747524212483879370204490653764995921339779 + (908612669862867742818404819834716847920449428 : Int) * 7) * (2183151232669487387155591431434576354971449378453 : Int) = (318239036213252558079099038229496782931364485775 : Int) * 7 * 311878747524212483879370204490653764995921339779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH4)) = N3.frac (318239036213252558079099038229496782931364485775) (2183151232669487387155591431434576354971449378453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2183151232669487387155591431434576354971449378453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2183151232669487387155591431434576354971449378453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318239036213252558079099038229496782931364485775 : Int) * 2183151232669487387155591431434576354971449378453 = (318239036213252558079099038229496782931364485775 : Int) * 2183151232669487387155591431434576354971449378453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH4)) = q11EdgeS000G012082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 3 2 q11EdgeS000G012082E0LogH4 q11EdgeS000G012082E0LogH3 q11EdgeS000G012082E0LogH4_exact hBridge32
theorem q11EdgeS000G012082E0LogH2_exact : hsum (q11EdgeS000G012082E0LogY ^ 2) 2 4 = q11EdgeS000G012082E0LogH2 := by
  have hBridge1 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt2 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge6 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge8 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogH2 = N3.frac (124828232566491912861418833956555243160833107098258298595022415537290592) (612673532553195531149865862893866944253279596499204633508351469761858585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E0LogH3 = N3.frac (318239036213252558079099038229496782931364485775) (2183151232669487387155591431434576354971449378453) := rfl
  have hInt19 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2183151232669487387155591431434576354971449378453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122534706510639106229973172578773388850655919299840926701670293952371717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1441385747734549222321 : Int) * (318239036213252558079099038229496782931364485775 : Int) * (122534706510639106229973172578773388850655919299840926701670293952371717 : Int) = (458705211170561326289132275556370862035437559683474378670424316983775 : Int) * 56127447644022165459889 * 2183151232669487387155591431434576354971449378453 := rfl
  have hBridge23 : ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH3) = N3.frac (458705211170561326289132275556370862035437559683474378670424316983775) (122534706510639106229973172578773388850655919299840926701670293952371717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122534706510639106229973172578773388850655919299840926701670293952371717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (612673532553195531149865862893866944253279596499204633508351469761858585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122534706510639106229973172578773388850655919299840926701670293952371717 + (458705211170561326289132275556370862035437559683474378670424316983775 : Int) * 5) * (612673532553195531149865862893866944253279596499204633508351469761858585 : Int) = (124828232566491912861418833956555243160833107098258298595022415537290592 : Int) * 5 * 122534706510639106229973172578773388850655919299840926701670293952371717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH3)) = N3.frac (124828232566491912861418833956555243160833107098258298595022415537290592) (612673532553195531149865862893866944253279596499204633508351469761858585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (612673532553195531149865862893866944253279596499204633508351469761858585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (612673532553195531149865862893866944253279596499204633508351469761858585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124828232566491912861418833956555243160833107098258298595022415537290592 : Int) * 612673532553195531149865862893866944253279596499204633508351469761858585 = (124828232566491912861418833956555243160833107098258298595022415537290592 : Int) * 612673532553195531149865862893866944253279596499204633508351469761858585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH3)) = q11EdgeS000G012082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 2 3 q11EdgeS000G012082E0LogH3 q11EdgeS000G012082E0LogH2 q11EdgeS000G012082E0LogH3_exact hBridge32
theorem q11EdgeS000G012082E0LogH1_exact : hsum (q11EdgeS000G012082E0LogY ^ 2) 1 5 = q11EdgeS000G012082E0LogH1 := by
  have hBridge1 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt2 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge6 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge8 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogH1 = N3.frac (11642526175755432490851212363478787795074234886920853327143201300045386724416786740011625636387) (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E0LogH2 = N3.frac (124828232566491912861418833956555243160833107098258298595022415537290592) (612673532553195531149865862893866944253279596499204633508351469761858585) := rfl
  have hInt19 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (612673532553195531149865862893866944253279596499204633508351469761858585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1441385747734549222321 : Int) * (124828232566491912861418833956555243160833107098258298595022415537290592 : Int) * (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 : Int) = (179925635336235154144636653977829247037594350581019052864831173067520328560471935728989704032 : Int) * 56127447644022165459889 * 612673532553195531149865862893866944253279596499204633508351469761858585 := rfl
  have hBridge23 : ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH2) = N3.frac (179925635336235154144636653977829247037594350581019052864831173067520328560471935728989704032) (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 + (179925635336235154144636653977829247037594350581019052864831173067520328560471935728989704032 : Int) * 3) * (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 : Int) = (11642526175755432490851212363478787795074234886920853327143201300045386724416786740011625636387 : Int) * 3 * 34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH2)) = N3.frac (11642526175755432490851212363478787795074234886920853327143201300045386724416786740011625636387) (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11642526175755432490851212363478787795074234886920853327143201300045386724416786740011625636387 : Int) * 34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 = (11642526175755432490851212363478787795074234886920853327143201300045386724416786740011625636387 : Int) * 34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH2)) = q11EdgeS000G012082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 1 4 q11EdgeS000G012082E0LogH2 q11EdgeS000G012082E0LogH1 q11EdgeS000G012082E0LogH2_exact hBridge32
theorem q11EdgeS000G012082E0LogH0_exact : hsum (q11EdgeS000G012082E0LogY ^ 2) 0 6 = q11EdgeS000G012082E0LogH0 := by
  have hBridge1 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt2 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge6 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge8 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E0LogH0 = N3.frac (1946880906387516340321401261401282930565547780659886496623593060448817792946394402670647128288251486123189472179620012) (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E0LogH1 = N3.frac (11642526175755432490851212363478787795074234886920853327143201300045386724416786740011625636387) (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065) := rfl
  have hInt19 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1441385747734549222321 : Int) * (11642526175755432490851212363478787795074234886920853327143201300045386724416786740011625636387 : Int) * (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 : Int) = (16781371297360305898386684499234282053570922929989440253473538767568034793228068295015400048741270801796057570194227 : Int) * 56127447644022165459889 * 34387801621257592010119727128502875644109921609019502822835110380933599187568944412847907797065 := rfl
  have hBridge23 : ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH1) = N3.frac (16781371297360305898386684499234282053570922929989440253473538767568034793228068295015400048741270801796057570194227) (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 + (16781371297360305898386684499234282053570922929989440253473538767568034793228068295015400048741270801796057570194227 : Int) * 1) * (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 : Int) = (1946880906387516340321401261401282930565547780659886496623593060448817792946394402670647128288251486123189472179620012 : Int) * 1 * 1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH1)) = N3.frac (1946880906387516340321401261401282930565547780659886496623593060448817792946394402670647128288251486123189472179620012) (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1946880906387516340321401261401282930565547780659886496623593060448817792946394402670647128288251486123189472179620012 : Int) * 1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 = (1946880906387516340321401261401282930565547780659886496623593060448817792946394402670647128288251486123189472179620012 : Int) * 1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082E0LogY ^ 2) * q11EdgeS000G012082E0LogH1)) = q11EdgeS000G012082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 0 5 q11EdgeS000G012082E0LogH1 q11EdgeS000G012082E0LogH0 q11EdgeS000G012082E0LogH1_exact hBridge32
theorem q11EdgeS000G012082E0LogP0_exact : (q11EdgeS000G012082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082E0LogP0 := by
  have hBridge1 : q11EdgeS000G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082E0LogP1_exact : (q11EdgeS000G012082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082E0LogP1 := by
  have hBridge1 : q11EdgeS000G012082E0LogP1 = N3.frac (1441385747734549222321) (56127447644022165459889) := rfl
  have hBridge2 : q11EdgeS000G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt4 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge8 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge10 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1441385747734549222321 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 1 * 56127447644022165459889 := rfl
  have hBridge15 : (q11EdgeS000G012082E0LogP0 * (q11EdgeS000G012082E0LogY ^ 2)) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1441385747734549222321 : Int) * 56127447644022165459889 = (1441385747734549222321 : Int) * 56127447644022165459889 := rfl
  have hBridge19 : (q11EdgeS000G012082E0LogP0 * (q11EdgeS000G012082E0LogY ^ 2)) = q11EdgeS000G012082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 0 q11EdgeS000G012082E0LogP0 q11EdgeS000G012082E0LogP1 q11EdgeS000G012082E0LogP0_exact hBridge19
theorem q11EdgeS000G012082E0LogP2_exact : (q11EdgeS000G012082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082E0LogP2 := by
  have hBridge1 : q11EdgeS000G012082E0LogP2 = N3.frac (2077592873772285568586409877586385884627041) (3150290379032449332114850550410644090867892321) := rfl
  have hBridge2 : q11EdgeS000G012082E0LogP1 = N3.frac (1441385747734549222321) (56127447644022165459889) := rfl
  have hBridge3 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt4 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge8 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge10 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge9.trans hBridge8
  have hInt11 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3150290379032449332114850550410644090867892321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1441385747734549222321 : Int) * (1441385747734549222321 : Int) * (3150290379032449332114850550410644090867892321 : Int) = (2077592873772285568586409877586385884627041 : Int) * 56127447644022165459889 * 56127447644022165459889 := rfl
  have hBridge15 : (q11EdgeS000G012082E0LogP1 * (q11EdgeS000G012082E0LogY ^ 2)) = N3.frac (2077592873772285568586409877586385884627041) (3150290379032449332114850550410644090867892321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3150290379032449332114850550410644090867892321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3150290379032449332114850550410644090867892321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2077592873772285568586409877586385884627041 : Int) * 3150290379032449332114850550410644090867892321 = (2077592873772285568586409877586385884627041 : Int) * 3150290379032449332114850550410644090867892321 := rfl
  have hBridge19 : (q11EdgeS000G012082E0LogP1 * (q11EdgeS000G012082E0LogY ^ 2)) = q11EdgeS000G012082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 1 q11EdgeS000G012082E0LogP1 q11EdgeS000G012082E0LogP2 q11EdgeS000G012082E0LogP1_exact hBridge19
theorem q11EdgeS000G012082E0LogP3_exact : (q11EdgeS000G012082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082E0LogP3 := by
  have hBridge1 : q11EdgeS000G012082E0LogP3 = N3.frac (2994612757850236771903326017500910058213835868234431595677382161) (176817758312610542900394188425358425469921961471631928862439096612369) := rfl
  have hBridge2 : q11EdgeS000G012082E0LogP2 = N3.frac (2077592873772285568586409877586385884627041) (3150290379032449332114850550410644090867892321) := rfl
  have hBridge3 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt4 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge8 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge10 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge9.trans hBridge8
  have hInt11 : (3150290379032449332114850550410644090867892321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176817758312610542900394188425358425469921961471631928862439096612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2077592873772285568586409877586385884627041 : Int) * (1441385747734549222321 : Int) * (176817758312610542900394188425358425469921961471631928862439096612369 : Int) = (2994612757850236771903326017500910058213835868234431595677382161 : Int) * 3150290379032449332114850550410644090867892321 * 56127447644022165459889 := rfl
  have hBridge15 : (q11EdgeS000G012082E0LogP2 * (q11EdgeS000G012082E0LogY ^ 2)) = N3.frac (2994612757850236771903326017500910058213835868234431595677382161) (176817758312610542900394188425358425469921961471631928862439096612369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176817758312610542900394188425358425469921961471631928862439096612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176817758312610542900394188425358425469921961471631928862439096612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2994612757850236771903326017500910058213835868234431595677382161 : Int) * 176817758312610542900394188425358425469921961471631928862439096612369 = (2994612757850236771903326017500910058213835868234431595677382161 : Int) * 176817758312610542900394188425358425469921961471631928862439096612369 := rfl
  have hBridge19 : (q11EdgeS000G012082E0LogP2 * (q11EdgeS000G012082E0LogY ^ 2)) = q11EdgeS000G012082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 2 q11EdgeS000G012082E0LogP2 q11EdgeS000G012082E0LogP3 q11EdgeS000G012082E0LogP2_exact hBridge19
theorem q11EdgeS000G012082E0LogP4_exact : (q11EdgeS000G012082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082E0LogP4 := by
  have hBridge1 : q11EdgeS000G012082E0LogP4 = N3.frac (4316392149149384116028180692107389906586982817841219731989783013057751438571668415681) (9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041) := rfl
  have hBridge2 : q11EdgeS000G012082E0LogP3 = N3.frac (2994612757850236771903326017500910058213835868234431595677382161) (176817758312610542900394188425358425469921961471631928862439096612369) := rfl
  have hBridge3 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt4 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge8 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge10 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge9.trans hBridge8
  have hInt11 : (176817758312610542900394188425358425469921961471631928862439096612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2994612757850236771903326017500910058213835868234431595677382161 : Int) * (1441385747734549222321 : Int) * (9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041 : Int) = (4316392149149384116028180692107389906586982817841219731989783013057751438571668415681 : Int) * 176817758312610542900394188425358425469921961471631928862439096612369 * 56127447644022165459889 := rfl
  have hBridge15 : (q11EdgeS000G012082E0LogP3 * (q11EdgeS000G012082E0LogY ^ 2)) = N3.frac (4316392149149384116028180692107389906586982817841219731989783013057751438571668415681) (9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4316392149149384116028180692107389906586982817841219731989783013057751438571668415681 : Int) * 9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041 = (4316392149149384116028180692107389906586982817841219731989783013057751438571668415681 : Int) * 9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041 := rfl
  have hBridge19 : (q11EdgeS000G012082E0LogP3 * (q11EdgeS000G012082E0LogY ^ 2)) = q11EdgeS000G012082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 3 q11EdgeS000G012082E0LogP3 q11EdgeS000G012082E0LogP4 q11EdgeS000G012082E0LogP3_exact hBridge19
theorem q11EdgeS000G012082E0LogP5_exact : (q11EdgeS000G012082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082E0LogP5 := by
  have hBridge1 : q11EdgeS000G012082E0LogP5 = N3.frac (6221586125417222935061363844028797363434089247870824494972290342835332969585056399836402736468956711615601) (557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449) := rfl
  have hBridge2 : q11EdgeS000G012082E0LogP4 = N3.frac (4316392149149384116028180692107389906586982817841219731989783013057751438571668415681) (9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041) := rfl
  have hBridge3 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt4 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge8 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge10 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge9.trans hBridge8
  have hInt11 : (9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4316392149149384116028180692107389906586982817841219731989783013057751438571668415681 : Int) * (1441385747734549222321 : Int) * (557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449 : Int) = (6221586125417222935061363844028797363434089247870824494972290342835332969585056399836402736468956711615601 : Int) * 9924329472224413278533831783117713028603151979515008029678242534179970905503302860850767041 * 56127447644022165459889 := rfl
  have hBridge15 : (q11EdgeS000G012082E0LogP4 * (q11EdgeS000G012082E0LogY ^ 2)) = N3.frac (6221586125417222935061363844028797363434089247870824494972290342835332969585056399836402736468956711615601) (557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6221586125417222935061363844028797363434089247870824494972290342835332969585056399836402736468956711615601 : Int) * 557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449 = (6221586125417222935061363844028797363434089247870824494972290342835332969585056399836402736468956711615601 : Int) * 557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449 := rfl
  have hBridge19 : (q11EdgeS000G012082E0LogP4 * (q11EdgeS000G012082E0LogY ^ 2)) = q11EdgeS000G012082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 4 q11EdgeS000G012082E0LogP4 q11EdgeS000G012082E0LogP5 q11EdgeS000G012082E0LogP4_exact hBridge19
theorem q11EdgeS000G012082E0LogP6_exact : (q11EdgeS000G012082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082E0LogP6 := by
  have hBridge1 : q11EdgeS000G012082E0LogP6 = N3.frac (8967705569479400816947301093773049473250055458646361983155954397955565956132997105885118760660904973782145082314400182041029921) (31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161) := rfl
  have hBridge2 : q11EdgeS000G012082E0LogP5 = N3.frac (6221586125417222935061363844028797363434089247870824494972290342835332969585056399836402736468956711615601) (557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449) := rfl
  have hBridge3 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hInt4 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge8 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge10 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge9.trans hBridge8
  have hInt11 : (557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6221586125417222935061363844028797363434089247870824494972290342835332969585056399836402736468956711615601 : Int) * (1441385747734549222321 : Int) * (31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161 : Int) = (8967705569479400816947301093773049473250055458646361983155954397955565956132997105885118760660904973782145082314400182041029921 : Int) * 557027282854301885836367843261774501735058256199104489572906066863275543478547282648089964859887508029262168718449 * 56127447644022165459889 := rfl
  have hBridge15 : (q11EdgeS000G012082E0LogP5 * (q11EdgeS000G012082E0LogY ^ 2)) = N3.frac (8967705569479400816947301093773049473250055458646361983155954397955565956132997105885118760660904973782145082314400182041029921) (31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8967705569479400816947301093773049473250055458646361983155954397955565956132997105885118760660904973782145082314400182041029921 : Int) * 31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161 = (8967705569479400816947301093773049473250055458646361983155954397955565956132997105885118760660904973782145082314400182041029921 : Int) * 31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161 := rfl
  have hBridge19 : (q11EdgeS000G012082E0LogP5 * (q11EdgeS000G012082E0LogY ^ 2)) = q11EdgeS000G012082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0LogY ^ 2) 5 q11EdgeS000G012082E0LogP5 q11EdgeS000G012082E0LogP6 q11EdgeS000G012082E0LogP5_exact hBridge19
def q11EdgeS000G012082E0LogPositive : QI := ⟨((1930909147141 : Rat) / 1099511627776), ((1930909147351 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082E0LogPositive_exact : logPos q11EdgeS000G012082E0LogArgument q11EdgeS000G012082E0LogK = q11EdgeS000G012082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082E0LogArgument q11EdgeS000G012082E0LogK q11EdgeS000G012082E0LogDown q11EdgeS000G012082E0LogUp q11EdgeS000G012082E0LogY q11EdgeS000G012082E0LogH0 q11EdgeS000G012082E0LogP6 q11EdgeS000G012082E0LogPositive
    q11EdgeS000G012082E0LogDown_exact q11EdgeS000G012082E0LogUp_exact q11EdgeS000G012082E0LogY_exact q11EdgeS000G012082E0LogH0_exact q11EdgeS000G012082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E0LogDown = N3.frac (99473367111) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G012082E0LogUp = N3.frac (795786936889) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082E0LogY = N3.frac (-37965586361) (236912320583) := rfl
  have hBridge7 : q11EdgeS000G012082E0LogH0 = N3.frac (1946880906387516340321401261401282930565547780659886496623593060448817792946394402670647128288251486123189472179620012) (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785) := rfl
  have hBridge8 : q11EdgeS000G012082E0LogP6 = N3.frac (8967705569479400816947301093773049473250055458646361983155954397955565956132997105885118760660904973782145082314400182041029921) (31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (99473367111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99473367110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (236912320583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236912320582 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-37965586361 : Int) * 1 < (0 : Int) * 236912320583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37965586360 rfl
  have hBridge16 : q11EdgeS000G012082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082E0LogY) = N3.frac (37965586361) (236912320583) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37965586361) (236912320583))
  have hInt18 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-37965586361 : Int) * (1946880906387516340321401261401282930565547780659886496623593060448817792946394402670647128288251486123189472179620012 : Int) * (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 : Int) = (-73914475186037208150770826086264742976581470837914806356020757246589885338459753338159462588784257898096542990801370469749856332 : Int) * 236912320583 * 1930099535090156034423014576902048648511976857729897056370119521681249758153166334375631728239510215321393414609425785 := rfl
  have hBridge22 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0) = N3.frac (-73914475186037208150770826086264742976581470837914806356020757246589885338459753338159462588784257898096542990801370469749856332) (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73914475186037208150770826086264742976581470837914806356020757246589885338459753338159462588784257898096542990801370469749856332 : Int) * (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 : Int) = (-147828950372074416301541652172529485953162941675829612712041514493179770676919506676318925177568515796193085981602740939499712664 : Int) * 1 * 457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) = N3.frac (-147828950372074416301541652172529485953162941675829612712041514493179770676919506676318925177568515796193085981602740939499712664) (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7406949903307022021405405113606964430897468779519353365781645799168148288101428233169015945514863336091609048792650482772889227107651088725254349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37965586361 : Int) * (8967705569479400816947301093773049473250055458646361983155954397955565956132997105885118760660904973782145082314400182041029921 : Int) * (7406949903307022021405405113606964430897468779519353365781645799168148288101428233169015945514863336091609048792650482772889227107651088725254349863 : Int) = (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481 : Int) * 236912320583 * 31264519654696754743346386959682049601315937735750347072871488724959809441104030930115267594600662086460607250758915600423149931843792161 := rfl
  have hBridge32 : ((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) = N3.frac (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481) (7406949903307022021405405113606964430897468779519353365781645799168148288101428233169015945514863336091609048792650482772889227107651088725254349863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (236912320583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-37965586361 : Int) * (-37965586361 : Int) * (56127447644022165459889 : Int) = (1441385747734549222321 : Int) * 236912320583 * 236912320583 := rfl
  have hBridge37 : (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) = N3.frac (1441385747734549222321) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082E0LogY ^ 2) = (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogY) := pow_two q11EdgeS000G012082E0LogY
  have hBridge39 : (q11EdgeS000G012082E0LogY ^ 2) = N3.frac (1441385747734549222321) (56127447644022165459889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 56127447644022165459889 - (1441385747734549222321 : Int) * 1) * (56127447644022165459889 : Int) = (54686061896287616237568 : Int) * 1 * 56127447644022165459889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2)) = N3.frac (54686061896287616237568) (56127447644022165459889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7406949903307022021405405113606964430897468779519353365781645799168148288101428233169015945514863336091609048792650482772889227107651088725254349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56127447644022165459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7216735089112676384093222533374592040293340186755106224891706744442005745872324099224901476246637297803205350410773389836405782135342706479025094656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54686061896287616237568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481 : Int) * 56127447644022165459889 * (7216735089112676384093222533374592040293340186755106224891706744442005745872324099224901476246637297803205350410773389836405782135342706479025094656 : Int) = (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481 : Int) * 7406949903307022021405405113606964430897468779519353365781645799168148288101428233169015945514863336091609048792650482772889227107651088725254349863 * (54686061896287616237568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))) = N3.frac (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481) (7216735089112676384093222533374592040293340186755106224891706744442005745872324099224901476246637297803205350410773389836405782135342706479025094656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7216735089112676384093222533374592040293340186755106224891706744442005745872324099224901476246637297803205350410773389836405782135342706479025094656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481 : Int) * (3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328 : Int) = (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481 : Int) * 1 * 7216735089112676384093222533374592040293340186755106224891706744442005745872324099224901476246637297803205350410773389836405782135342706479025094656 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2)))) = N3.frac (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481) (3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G012082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G012082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G012082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795786936889 : Int) * 137438953472 - (99473367111 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G012082E0LogUp - q11EdgeS000G012082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795786936888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (99473367111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (795786936888 : Int) = (1 : Int) * 1099511627776 * (99473367111 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082E0LogUp - q11EdgeS000G012082E0LogDown) / q11EdgeS000G012082E0LogDown) = N3.frac (1) (795786936888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-147828950372074416301541652172529485953162941675829612712041514493179770676919506676318925177568515796193085981602740939499712664 : Int) * 3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328 - (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481 : Int) * 457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655) * (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) = (-1347363855411651445680398434916432031676983366725413290121162634972768341551114381784454096089046466267947003850916316025153193753160093300772096500747 : Int) * 457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 * 3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) = N3.frac (-1347363855411651445680398434916432031676983366725413290121162634972768341551114381784454096089046466267947003850916316025153193753160093300772096500747) (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1347363855411651445680398434916432031676983366725413290121162634972768341551114381784454096089046466267947003850916316025153193753160093300772096500747 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840) * (397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 : Int) = (697999083204938934055287787559482845925707838602488020017967085585774104996550833549357802149487288318176350015975662536212366206392564982050531489471381048695924709 : Int) * 4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) + ((q11EdgeS000G012082E0LogK : Rat) * L2.lo)) = N3.frac (697999083204938934055287787559482845925707838602488020017967085585774104996550833549357802149487288318176350015975662536212366206392564982050531489471381048695924709) (397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-147828950372074416301541652172529485953162941675829612712041514493179770676919506676318925177568515796193085981602740939499712664 : Int) * 3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328 + (340464200258090877526346712061510469111000539863277920029974614026959801148198839225244537652612877218540469922438813865192842711110507481 : Int) * 457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655) * (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) = (-1347363854625179143084208507830571126814894183079002043036990639703526983148837241132114777478731584290411257476087830504319533724564626638106824219637 : Int) * 457264359814378304234717212876300256405731347233582353042345778422574861843674160626122637143825178339125315020213317309466432655 * 3608367544556338192046611266687296020146670093377553112445853372221002872936162049612450738123318648901602675205386694918202891067671353239512547328 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) = N3.frac (-1347363854625179143084208507830571126814894183079002043036990639703526983148837241132114777478731584290411257476087830504319533724564626638106824219637) (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795786936888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1347363854625179143084208507830571126814894183079002043036990639703526983148837241132114777478731584290411257476087830504319533724564626638106824219637 : Int) * 795786936888 + (1 : Int) * 4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840) * (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) = (-1347363854619941981828130823971210996849262237226364627988109956292221379891640917132833980720413057330896580171266734970299496986463749199538793683957 : Int) * 4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 * 795786936888 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) + ((q11EdgeS000G012082E0LogUp - q11EdgeS000G012082E0LogDown) / q11EdgeS000G012082E0LogDown)) = N3.frac (-1347363854619941981828130823971210996849262237226364627988109956292221379891640917132833980720413057330896580171266734970299496986463749199538793683957) (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1347363854619941981828130823971210996849262237226364627988109956292221379891640917132833980720413057330896580171266734970299496986463749199538793683957 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840) * (397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 : Int) = (697999083280442232229647166802104148212157522510771267283101981916998563995621797083366390017544273261466828291965851151372140036451903456240754786050692537703389211 : Int) * 4167664513962570611813836013023826903269403957851073844874960644915258318241267167302380602532433039481351089862221632630524339183160412991636992163840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) + ((q11EdgeS000G012082E0LogUp - q11EdgeS000G012082E0LogDown) / q11EdgeS000G012082E0LogDown)) + ((q11EdgeS000G012082E0LogK : Rat) * L2.hi)) = N3.frac (697999083280442232229647166802104148212157522510771267283101981916998563995621797083366390017544273261466828291965851151372140036451903456240754786050692537703389211) (397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930909147141 : Int) * 397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 ≤ (697999083204938934055287787559482845925707838602488020017967085585774104996550833549357802149487288318176350015975662536212366206392564982050531489471381048695924709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295847251438453755263638922382687224098947340641442388774982397882834583040380638637778994973723863553243956323777576627700038728561026217350638618414098850129117184 rfl
  have hInt115 : (697999083204938934055287787559482845925707838602488020017967085585774104996550833549357802149487288318176350015975662536212366206392564982050531489471381048695924709 : Int) * 1099511627776 < ((1930909147141 : Int)+1) * 397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101612209197930313398416666627916385297930325627008714900379296921858478620506809415808022327113943098953985443173186371884573086239275619772945381585901149870882815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) + ((q11EdgeS000G012082E0LogK : Rat) * L2.lo))) = N3.frac (1930909147141) 1099511627776 := root129_rdn_cert (1930909147141 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930909147351 : Int)-1) * 397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 < (697999083280442232229647166802104148212157522510771267283101981916998563995621797083366390017544273261466828291965851151372140036451903456240754786050692537703389211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243574256580753541961474933273775442068701780694731837990003552995471482929423976608553408422659092079412589490654263919065413861934522545357170582349724058686324735 rfl
  have hInt119 : (697999083280442232229647166802104148212157522510771267283101981916998563995621797083366390017544273261466828291965851151372140036451903456240754786050692537703389211 : Int) * 1099511627776 ≤ (1930909147351 : Int) * 397459460636384068662055589010603609396877666268451103675361694804693061660887448053587017300837806652197941766950762999584611814800301837123584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153885204055630526700580655736828167328175885573719265685358141809221578731463471445033608878178714572785352276296499080519197952865779291766413417650275941313675264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) + ((q11EdgeS000G012082E0LogUp - q11EdgeS000G012082E0LogDown) / q11EdgeS000G012082E0LogDown)) + ((q11EdgeS000G012082E0LogK : Rat) * L2.hi))) = N3.frac (1930909147351) 1099511627776 := root129_rup_cert (1930909147351 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082E0LogPositive.lo = N3.frac (1930909147141) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G012082E0LogPositive.hi = N3.frac (1930909147351) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930909147141 : Int) * 1099511627776 = (1930909147141 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) + ((q11EdgeS000G012082E0LogK : Rat) * L2.lo))) = q11EdgeS000G012082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930909147351 : Int) * 1099511627776 = (1930909147351 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082E0LogY * q11EdgeS000G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082E0LogY) * q11EdgeS000G012082E0LogP6) / ((1 : Rat) - (q11EdgeS000G012082E0LogY ^ 2))))) + ((q11EdgeS000G012082E0LogUp - q11EdgeS000G012082E0LogDown) / q11EdgeS000G012082E0LogDown)) + ((q11EdgeS000G012082E0LogK : Rat) * L2.hi))) = q11EdgeS000G012082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082E0LogValue : QI := ⟨((1930909147141 : Rat) / 1099511627776), ((1930909147351 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082E0LogValue_exact : logI q11EdgeS000G012082E0LogArgument = q11EdgeS000G012082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082E0LogArgument q11EdgeS000G012082E0LogK q11EdgeS000G012082E0LogPositive q11EdgeS000G012082E0LogValue q11EdgeS000G012082E0LogK_exact q11EdgeS000G012082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E0LogArgument = N3.frac (9048713384826732128717645171205306830643761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (9048713384826732128717645171205306830643761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9048713384826732128717645171205306830643760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082E0LogPositive.lo = N3.frac (1930909147141) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G012082E0LogPositive.hi = N3.frac (1930909147351) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082E0LogValue.lo = N3.frac (1930909147141) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G012082E0LogValue.hi = N3.frac (1930909147351) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930909147141 : Int) * 1099511627776 = (1930909147141 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G012082E0LogPositive.lo = q11EdgeS000G012082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930909147351 : Int) * 1099511627776 = (1930909147351 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082E0LogPositive.hi = q11EdgeS000G012082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082E0AtanMagnitude : Rat := ((3007982741364239890681 : Rat) / 27444716825000000000)
def q11EdgeS000G012082E0AtanReduced : Rat := ((27444716825000000000 : Rat) / 3007982741364239890681)
def q11EdgeS000G012082E0AtanRatio : Rat := ((27444716825000000000 : Rat) / 3007982741364239890681)
def q11EdgeS000G012082E0AtanDown : Rat := ((5015950533 : Rat) / 549755813888)
def q11EdgeS000G012082E0AtanUp : Rat := ((10031901067 : Rat) / 1099511627776)
def q11EdgeS000G012082E0AtanIndex : Nat := 0
theorem q11EdgeS000G012082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082E0AtanArgument = q11EdgeS000G012082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082E0AtanArgument = N3.frac (3007982741364239890681) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (3007982741364239890681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007982741364239890681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082E0AtanMagnitude = N3.frac (3007982741364239890681) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007982741364239890681 : Int) * 27444716825000000000 = (3007982741364239890681 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082E0AtanArgument = q11EdgeS000G012082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082E0AtanMagnitude = q11EdgeS000G012082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G012082E0AtanMagnitude = N3.frac (3007982741364239890681) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (3007982741364239890681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980538024539239890680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (3007982741364239890681 : Int) = (27444716825000000000 : Int) * 1 * (3007982741364239890681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082E0AtanMagnitude) = N3.frac (27444716825000000000) (3007982741364239890681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082E0AtanReduced = N3.frac (27444716825000000000) (3007982741364239890681) := rfl
  have hInt14 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 3007982741364239890681 = (27444716825000000000 : Int) * 3007982741364239890681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082E0AtanMagnitude) = q11EdgeS000G012082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082E0AtanIndex_exact : atIdx q11EdgeS000G012082E0AtanReduced = q11EdgeS000G012082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G012082E0AtanReduced = N3.frac (27444716825000000000) (3007982741364239890681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007982741364239890681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007982741364239890680 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 3007982741364239890681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2788425006764239890680 rfl
  have hBridge13 : q11EdgeS000G012082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082E0AtanIndex]
theorem q11EdgeS000G012082E0AtanRatio_exact : (q11EdgeS000G012082E0AtanReduced - (q11EdgeS000G012082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082E0AtanReduced * ((q11EdgeS000G012082E0AtanIndex : Rat) / 4)) = q11EdgeS000G012082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G012082E0AtanReduced = N3.frac (27444716825000000000) (3007982741364239890681) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 3007982741364239890681) * (3007982741364239890681 : Int) = (27444716825000000000 : Int) * 3007982741364239890681 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082E0AtanReduced - ((q11EdgeS000G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (3007982741364239890681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007982741364239890681 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082E0AtanReduced * ((q11EdgeS000G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082E0AtanReduced * ((q11EdgeS000G012082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (3007982741364239890681 : Int) = (27444716825000000000 : Int) * 3007982741364239890681 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082E0AtanReduced - ((q11EdgeS000G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082E0AtanReduced * ((q11EdgeS000G012082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (3007982741364239890681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082E0AtanRatio = N3.frac (27444716825000000000) (3007982741364239890681) := rfl
  have hInt35 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007982741364239890681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 3007982741364239890681 = (27444716825000000000 : Int) * 3007982741364239890681 := rfl
  have hBridge38 : ((q11EdgeS000G012082E0AtanReduced - ((q11EdgeS000G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082E0AtanReduced * ((q11EdgeS000G012082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082E0AtanDown_exact : rdn q11EdgeS000G012082E0AtanRatio = q11EdgeS000G012082E0AtanDown := by
  have hBridge1 : q11EdgeS000G012082E0AtanRatio = N3.frac (27444716825000000000) (3007982741364239890681) := rfl
  have hInt2 : 0 < (3007982741364239890681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10031901066 : Int) * 3007982741364239890681 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505604077597552634054 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((10031901066 : Int)+1) * 3007982741364239890681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2502378663766687256626 rfl
  have hBridge5 : (rdn q11EdgeS000G012082E0AtanRatio) = N3.frac (10031901066) 1099511627776 := root129_rdn_cert (10031901066 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10031901066 : Int) * 549755813888 = (5015950533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082E0AtanRatio) = q11EdgeS000G012082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082E0AtanUp_exact : rup q11EdgeS000G012082E0AtanRatio = q11EdgeS000G012082E0AtanUp := by
  have hBridge1 : q11EdgeS000G012082E0AtanRatio = N3.frac (27444716825000000000) (3007982741364239890681) := rfl
  have hInt2 : 0 < (3007982741364239890681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10031901067 : Int)-1) * 3007982741364239890681 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505604077597552634053 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (10031901067 : Int) * 3007982741364239890681 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2502378663766687256627 rfl
  have hBridge5 : (rup q11EdgeS000G012082E0AtanRatio) = N3.frac (10031901067) 1099511627776 := root129_rup_cert (10031901067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082E0AtanUp = N3.frac (10031901067) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10031901067 : Int) * 1099511627776 = (10031901067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082E0AtanRatio) = q11EdgeS000G012082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082E0AtanH0 : Rat := ((88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383 : Rat) / (35 * 2 ^ 390))
def q11EdgeS000G012082E0AtanH1 : Rat := ((292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139 : Rat) / (105 * 2 ^ 312))
def q11EdgeS000G012082E0AtanH2 : Rat := ((193237407507197604137478301633174204598664267135468580119349507098689263 : Rat) / (35 * 2 ^ 234))
def q11EdgeS000G012082E0AtanH3 : Rat := ((91337938458723897300506882233479827333878247845 : Rat) / (7 * 2 ^ 156))
def q11EdgeS000G012082E0AtanH4 : Rat := ((302210869645680427598653 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G012082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082E0AtanP1 : Rat := ((25159759749502984089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G012082E0AtanP2 : Rat := ((633013510652710460674872260315787159921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G012082E0AtanP3 : Rat := ((15926467846211643090219243837253112764477708876779761496969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G012082E0AtanP4 : Rat := ((400706104668869179877066662082664244428413997991998536009454913290971228726241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G012082E0AtanP5 : Rat := ((10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G012082E0AtanP6 : Rat := ((253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G012082E0AtanH6_exact : hsum (-q11EdgeS000G012082E0AtanDown ^ 2) 6 0 = q11EdgeS000G012082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge8 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (-25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082E0AtanH5_exact : hsum (-q11EdgeS000G012082E0AtanDown ^ 2) 5 1 = q11EdgeS000G012082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge8 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (-25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25159759749502984089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH6)) = q11EdgeS000G012082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E0AtanDown ^ 2) 5 0 q11EdgeS000G012082E0AtanH6 q11EdgeS000G012082E0AtanH5 q11EdgeS000G012082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dc3572d0fb510798 : q11EdgeS000G012082E0AtanH4 = N3.frac (302210869645680427598653) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanH4_exact : hsum (-q11EdgeS000G012082E0AtanDown ^ 2) 4 2 = q11EdgeS000G012082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge8 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (-25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E0AtanH4 = N3.frac (302210869645680427598653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc3572d0fb510798
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-25159759749502984089 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-2287250886318453099 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH5) = N3.frac (-2287250886318453099) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-2287250886318453099 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302210869645680427598653 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH5)) = N3.frac (302210869645680427598653) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302210869645680427598653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302210869645680427598653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH5)) = q11EdgeS000G012082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E0AtanDown ^ 2) 4 1 q11EdgeS000G012082E0AtanH5 q11EdgeS000G012082E0AtanH4 q11EdgeS000G012082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_61148906102170a1 : q11EdgeS000G012082E0AtanH3 = N3.frac (91337938458723897300506882233479827333878247845) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanH3_exact : hsum (-q11EdgeS000G012082E0AtanDown ^ 2) 3 3 = q11EdgeS000G012082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge8 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (-25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E0AtanH3 = N3.frac (91337938458723897300506882233479827333878247845) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_61148906102170a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E0AtanH4 = N3.frac (302210869645680427598653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc3572d0fb510798
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-25159759749502984089 : Int) * (302210869645680427598653 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-844839208219298174774258755408770659648013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH4) = N3.frac (-844839208219298174774258755408770659648013) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-844839208219298174774258755408770659648013 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91337938458723897300506882233479827333878247845 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH4)) = N3.frac (91337938458723897300506882233479827333878247845) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91337938458723897300506882233479827333878247845 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91337938458723897300506882233479827333878247845 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH4)) = q11EdgeS000G012082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E0AtanDown ^ 2) 3 2 q11EdgeS000G012082E0AtanH4 q11EdgeS000G012082E0AtanH3 q11EdgeS000G012082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d0de2d32c1b7699 : q11EdgeS000G012082E0AtanH2 = N3.frac (193237407507197604137478301633174204598664267135468580119349507098689263) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanH2_exact : hsum (-q11EdgeS000G012082E0AtanDown ^ 2) 2 4 = q11EdgeS000G012082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge8 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (-25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E0AtanH2 = N3.frac (193237407507197604137478301633174204598664267135468580119349507098689263) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d0de2d32c1b7699
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E0AtanH3 = N3.frac (91337938458723897300506882233479827333878247845) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_61148906102170a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-25159759749502984089 : Int) * (91337938458723897300506882233479827333878247845 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-2298040587636382138972502116501613993356817060448685040234233538205 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH3) = N3.frac (-2298040587636382138972502116501613993356817060448685040234233538205) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-2298040587636382138972502116501613993356817060448685040234233538205 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193237407507197604137478301633174204598664267135468580119349507098689263 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH3)) = N3.frac (193237407507197604137478301633174204598664267135468580119349507098689263) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193237407507197604137478301633174204598664267135468580119349507098689263 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193237407507197604137478301633174204598664267135468580119349507098689263 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH3)) = q11EdgeS000G012082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E0AtanDown ^ 2) 2 3 q11EdgeS000G012082E0AtanH3 q11EdgeS000G012082E0AtanH2 q11EdgeS000G012082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c889f335f19c8a2c : q11EdgeS000G012082E0AtanH1 = N3.frac (292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanH1_exact : hsum (-q11EdgeS000G012082E0AtanDown ^ 2) 1 5 = q11EdgeS000G012082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge8 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (-25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E0AtanH1 = N3.frac (292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c889f335f19c8a2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E0AtanH2 = N3.frac (193237407507197604137478301633174204598664267135468580119349507098689263) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d0de2d32c1b7699
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-25159759749502984089 : Int) * (193237407507197604137478301633174204598664267135468580119349507098689263 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-4861806747497896049743091983651289470270793266917904669362977648124046412986508239044136407 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH2) = N3.frac (-4861806747497896049743091983651289470270793266917904669362977648124046412986508239044136407) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-4861806747497896049743091983651289470270793266917904669362977648124046412986508239044136407 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH2)) = N3.frac (292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH2)) = q11EdgeS000G012082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E0AtanDown ^ 2) 1 4 q11EdgeS000G012082E0AtanH2 q11EdgeS000G012082E0AtanH1 q11EdgeS000G012082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2eabeb16a61f6579 : q11EdgeS000G012082E0AtanH0 = N3.frac (88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanH0_exact : hsum (-q11EdgeS000G012082E0AtanDown ^ 2) 0 6 = q11EdgeS000G012082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge8 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (-25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E0AtanH0 = N3.frac (88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2eabeb16a61f6579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E0AtanH1 = N3.frac (292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c889f335f19c8a2c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-25159759749502984089 : Int) * (292014892147069431639295144614417499299927696536147867177189005886499730994832990673734715414139 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-2449008176565764172989224012764598056294520860023830700774980330603297136029921170107834739967266076583788654211457 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH1) = N3.frac (-2449008176565764172989224012764598056294520860023830700774980330603297136029921170107834739967266076583788654211457) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-2449008176565764172989224012764598056294520860023830700774980330603297136029921170107834739967266076583788654211457 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH1)) = N3.frac (88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082E0AtanDown ^ 2)) * q11EdgeS000G012082E0AtanH1)) = q11EdgeS000G012082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E0AtanDown ^ 2) 0 5 q11EdgeS000G012082E0AtanH1 q11EdgeS000G012082E0AtanH0 q11EdgeS000G012082E0AtanH1_exact hBridge33
theorem q11EdgeS000G012082E0AtanP0_exact : (q11EdgeS000G012082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_333cd5f446b4b77c : q11EdgeS000G012082E0AtanP1 = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanP1_exact : (q11EdgeS000G012082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G012082E0AtanP1 = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_333cd5f446b4b77c
  have hBridge2 : q11EdgeS000G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge10 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25159759749502984089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E0AtanP0 * (q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25159759749502984089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (25159759749502984089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E0AtanP0 * (q11EdgeS000G012082E0AtanDown ^ 2)) = q11EdgeS000G012082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0AtanDown ^ 2) 0 q11EdgeS000G012082E0AtanP0 q11EdgeS000G012082E0AtanP1 q11EdgeS000G012082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76b24371c5453594 : q11EdgeS000G012082E0AtanP2 = N3.frac (633013510652710460674872260315787159921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanP2_exact : (q11EdgeS000G012082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G012082E0AtanP2 = N3.frac (633013510652710460674872260315787159921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_76b24371c5453594
  have hBridge2 : q11EdgeS000G012082E0AtanP1 = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_333cd5f446b4b77c
  have hBridge3 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge10 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25159759749502984089 : Int) * (25159759749502984089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (633013510652710460674872260315787159921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E0AtanP1 * (q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (633013510652710460674872260315787159921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (633013510652710460674872260315787159921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (633013510652710460674872260315787159921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E0AtanP1 * (q11EdgeS000G012082E0AtanDown ^ 2)) = q11EdgeS000G012082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0AtanDown ^ 2) 1 q11EdgeS000G012082E0AtanP1 q11EdgeS000G012082E0AtanP2 q11EdgeS000G012082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90289bae0cbf913a : q11EdgeS000G012082E0AtanP3 = N3.frac (15926467846211643090219243837253112764477708876779761496969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanP3_exact : (q11EdgeS000G012082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G012082E0AtanP3 = N3.frac (15926467846211643090219243837253112764477708876779761496969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_90289bae0cbf913a
  have hBridge2 : q11EdgeS000G012082E0AtanP2 = N3.frac (633013510652710460674872260315787159921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_76b24371c5453594
  have hBridge3 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge10 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (633013510652710460674872260315787159921 : Int) * (25159759749502984089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15926467846211643090219243837253112764477708876779761496969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E0AtanP2 * (q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (15926467846211643090219243837253112764477708876779761496969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15926467846211643090219243837253112764477708876779761496969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15926467846211643090219243837253112764477708876779761496969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E0AtanP2 * (q11EdgeS000G012082E0AtanDown ^ 2)) = q11EdgeS000G012082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0AtanDown ^ 2) 2 q11EdgeS000G012082E0AtanP2 q11EdgeS000G012082E0AtanP3 q11EdgeS000G012082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8105ea027285a68e : q11EdgeS000G012082E0AtanP4 = N3.frac (400706104668869179877066662082664244428413997991998536009454913290971228726241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanP4_exact : (q11EdgeS000G012082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G012082E0AtanP4 = N3.frac (400706104668869179877066662082664244428413997991998536009454913290971228726241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8105ea027285a68e
  have hBridge2 : q11EdgeS000G012082E0AtanP3 = N3.frac (15926467846211643090219243837253112764477708876779761496969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_90289bae0cbf913a
  have hBridge3 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge10 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15926467846211643090219243837253112764477708876779761496969 : Int) * (25159759749502984089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (400706104668869179877066662082664244428413997991998536009454913290971228726241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E0AtanP3 * (q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (400706104668869179877066662082664244428413997991998536009454913290971228726241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400706104668869179877066662082664244428413997991998536009454913290971228726241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (400706104668869179877066662082664244428413997991998536009454913290971228726241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E0AtanP3 * (q11EdgeS000G012082E0AtanDown ^ 2)) = q11EdgeS000G012082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0AtanDown ^ 2) 3 q11EdgeS000G012082E0AtanP3 q11EdgeS000G012082E0AtanP4 q11EdgeS000G012082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b2dcd4e7eea111bd : q11EdgeS000G012082E0AtanP5 = N3.frac (10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanP5_exact : (q11EdgeS000G012082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G012082E0AtanP5 = N3.frac (10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2dcd4e7eea111bd
  have hBridge2 : q11EdgeS000G012082E0AtanP4 = N3.frac (400706104668869179877066662082664244428413997991998536009454913290971228726241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8105ea027285a68e
  have hBridge3 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge10 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (400706104668869179877066662082664244428413997991998536009454913290971228726241 : Int) * (25159759749502984089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E0AtanP4 * (q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E0AtanP4 * (q11EdgeS000G012082E0AtanDown ^ 2)) = q11EdgeS000G012082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0AtanDown ^ 2) 4 q11EdgeS000G012082E0AtanP4 q11EdgeS000G012082E0AtanP5 q11EdgeS000G012082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_148e05e2eb8a998b : q11EdgeS000G012082E0AtanP6 = N3.frac (253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanP6_exact : (q11EdgeS000G012082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G012082E0AtanP6 = N3.frac (253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_148e05e2eb8a998b
  have hBridge2 : q11EdgeS000G012082E0AtanP5 = N3.frac (10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2dcd4e7eea111bd
  have hBridge3 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5015950533 : Int) * (5015950533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25159759749502984089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E0AtanDown ^ 2) = (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanDown) := pow_two q11EdgeS000G012082E0AtanDown
  have hBridge10 : (q11EdgeS000G012082E0AtanDown ^ 2) = N3.frac (25159759749502984089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10081669323627944560231272383957843874671427736263950730852464023772512420571784007279587959779449 : Int) * (25159759749502984089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E0AtanP5 * (q11EdgeS000G012082E0AtanDown ^ 2)) = N3.frac (253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E0AtanP5 * (q11EdgeS000G012082E0AtanDown ^ 2)) = q11EdgeS000G012082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E0AtanDown ^ 2) 5 q11EdgeS000G012082E0AtanP5 q11EdgeS000G012082E0AtanP6 q11EdgeS000G012082E0AtanP5_exact hBridge19
def q11EdgeS000G012082E0AtanSeries : QI := ⟨((1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Rat) / (455 * 2 ^ 507)), ((1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS000G012082E0AtanShifted : QI := ⟨((1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Rat) / (455 * 2 ^ 507)), ((1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS000G012082E0AtanPositive : QI := ⟨((5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429 : Rat) / (8678436279296875 * 2 ^ 507)), ((5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS000G012082E0AtanValue : QI := ⟨((107317325217 : Rat) / 68719476736), ((858538601737 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_24d7bdc0899b8c9e : q11EdgeS000G012082E0AtanSeries.lo = N3.frac (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34b8f8fc5d32f775 : q11EdgeS000G012082E0AtanSeries.hi = N3.frac (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanSeries_exact : atser q11EdgeS000G012082E0AtanRatio = q11EdgeS000G012082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082E0AtanRatio q11EdgeS000G012082E0AtanDown q11EdgeS000G012082E0AtanUp q11EdgeS000G012082E0AtanH0 q11EdgeS000G012082E0AtanP6 q11EdgeS000G012082E0AtanSeries
    q11EdgeS000G012082E0AtanDown_exact q11EdgeS000G012082E0AtanUp_exact q11EdgeS000G012082E0AtanH0_exact q11EdgeS000G012082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E0AtanDown = N3.frac (5015950533) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G012082E0AtanUp = N3.frac (10031901067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082E0AtanH0 = N3.frac (88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2eabeb16a61f6579
  have hBridge7 : q11EdgeS000G012082E0AtanP6 = N3.frac (253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_148e05e2eb8a998b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5015950533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5015950533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (5015950533 : Int) * (88258044871747067671332060600308930325322321444982576705503402245179813471017721848397848576202243769330262909633056383 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (442697987215977620727205118188107879029960361648757685801683174525023082060791921957916933761854935750568061294604059998727902139 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanH0) = N3.frac (442697987215977620727205118188107879029960361648757685801683174525023082060791921957916933761854935750568061294604059998727902139) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5015950533 : Int) * (253652378056413333458454520926528265800140282474921773492075012324680947942107022334577383777770304785843335796186961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1272307780908783964029241687597679108679779321354854428880878929345964969885156971822166332489852513842123331041381966395600213 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanP6) = N3.frac (1272307780908783964029241687597679108679779321354854428880878929345964969885156971822166332489852513842123331041381966395600213) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1272307780908783964029241687597679108679779321354854428880878929345964969885156971822166332489852513842123331041381966395600213 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1272307780908783964029241687597679108679779321354854428880878929345964969885156971822166332489852513842123331041381966395600213 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanP6) / (13 : Rat)) = N3.frac (1272307780908783964029241687597679108679779321354854428880878929345964969885156971822166332489852513842123331041381966395600213) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((442697987215977620727205118188107879029960361648757685801683174525023082060791921957916933761854935750568061294604059998727902139 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1272307780908783964029241687597679108679779321354854428880878929345964969885156971822166332489852513842123331041381966395600213 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanH0) - ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanP6) / (13 : Rat))) = N3.frac (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((442697987215977620727205118188107879029960361648757685801683174525023082060791921957916933761854935750568061294604059998727902139 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1272307780908783964029241687597679108679779321354854428880878929345964969885156971822166332489852513842123331041381966395600213 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1739364337869672714037335599525462314985891699711896552472918574069990296125490166777688402848079858882650173301561994189421905389068860383970078018466463 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanH0) + ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanP6) / (13 : Rat))) = N3.frac (1739364337869672714037335599525462314985891699711896552472918574069990296125490166777688402848079858882650173301561994189421905389068860383970078018466463) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10031901067 : Int) * 549755813888 - (5015950533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G012082E0AtanUp - q11EdgeS000G012082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((1739364337869672714037335599525462314985891699711896552472918574069990296125490166777688402848079858882650173301561994189421905389068860383970078018466463 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanH0) + ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G012082E0AtanUp - q11EdgeS000G012082E0AtanDown)) = N3.frac (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082E0AtanSeries.lo = N3.frac (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24d7bdc0899b8c9e
  have hBridge52 : q11EdgeS000G012082E0AtanSeries.hi = N3.frac (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34b8f8fc5d32f775
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanH0) - ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanP6) / (13 : Rat))) = q11EdgeS000G012082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanH0) + ((q11EdgeS000G012082E0AtanDown * q11EdgeS000G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G012082E0AtanUp - q11EdgeS000G012082E0AtanDown)) = q11EdgeS000G012082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e7264262f863c521 : q11EdgeS000G012082E0AtanShifted.lo = N3.frac (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd34a5b93c42c248 : q11EdgeS000G012082E0AtanShifted.hi = N3.frac (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanShifted_exact : atanS q11EdgeS000G012082E0AtanReduced = q11EdgeS000G012082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082E0AtanReduced q11EdgeS000G012082E0AtanRatio q11EdgeS000G012082E0AtanIndex q11EdgeS000G012082E0AtanSeries q11EdgeS000G012082E0AtanShifted
    q11EdgeS000G012082E0AtanIndex_exact q11EdgeS000G012082E0AtanRatio_exact q11EdgeS000G012082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E0AtanSeries.lo = N3.frac (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24d7bdc0899b8c9e
  have hBridge5 : q11EdgeS000G012082E0AtanSeries.hi = N3.frac (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34b8f8fc5d32f775
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082E0AtanSeries.lo) = N3.frac (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082E0AtanSeries.hi) = N3.frac (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082E0AtanShifted.lo = N3.frac (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7264262f863c521
  have hBridge17 : q11EdgeS000G012082E0AtanShifted.hi = N3.frac (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd34a5b93c42c248
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082E0AtanSeries.lo) = q11EdgeS000G012082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082E0AtanSeries.hi) = q11EdgeS000G012082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3792079c00e45f3b : q11EdgeS000G012082E0AtanPositive.lo = N3.frac (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c2de6f944d5cceb : q11EdgeS000G012082E0AtanPositive.hi = N3.frac (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E0AtanPositive_exact : atanP q11EdgeS000G012082E0AtanMagnitude = q11EdgeS000G012082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082E0AtanMagnitude q11EdgeS000G012082E0AtanReduced q11EdgeS000G012082E0AtanShifted q11EdgeS000G012082E0AtanPositive
    q11EdgeS000G012082E0AtanReduced_exact q11EdgeS000G012082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E0AtanMagnitude = N3.frac (3007982741364239890681) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (3007982741364239890681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980538024539239890680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082E0AtanShifted.lo = N3.frac (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7264262f863c521
  have hBridge24 : q11EdgeS000G012082E0AtanShifted.hi = N3.frac (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd34a5b93c42c248
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (1739364338043060847630325890697169680654335384906673426851893412160922475889838816821999115391382993269111214180190076911619172651938590478461797966508703 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082E0AtanShifted.hi) = N3.frac (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (1739364337869672714037335510463917651371014217664978420635380966485437801285680145116163348630531966921662145749918719899745936440435687487232430326451553 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082E0AtanShifted.lo) = N3.frac (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082E0AtanPositive.lo = N3.frac (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3792079c00e45f3b
  have hBridge46 : q11EdgeS000G012082E0AtanPositive.hi = N3.frac (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c2de6f944d5cceb
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082E0AtanShifted.hi) = q11EdgeS000G012082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082E0AtanShifted.lo) = q11EdgeS000G012082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082E0AtanValue_exact : atanI q11EdgeS000G012082E0AtanArgument = q11EdgeS000G012082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082E0AtanArgument q11EdgeS000G012082E0AtanMagnitude q11EdgeS000G012082E0AtanPositive q11EdgeS000G012082E0AtanValue
    q11EdgeS000G012082E0AtanMagnitude_exact q11EdgeS000G012082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E0AtanArgument = N3.frac (3007982741364239890681) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (3007982741364239890681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007982741364239890681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082E0AtanPositive.lo = N3.frac (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3792079c00e45f3b
  have hBridge10 : q11EdgeS000G012082E0AtanPositive.hi = N3.frac (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c2de6f944d5cceb
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1717077203472 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26159823405065404702953549887419431350079154327693977784127426616420671781511237680133571038553958761417906701859442401320380554194464429041704368470159012133972475904 rfl
  have hInt13 : (5678573828603411789412449842604953154455029805256064313799544812277017195006731606006359851843344350018993402167698473541345133482020823481343030473717345980761883910429 : Int) * 1099511627776 < ((1717077203472 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3610052888003002346410330903375660681585887962248464418736618599955212329595751756635998977809801489245548502668354991947297421517040530295725092636329840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS000G012082E0AtanPositive.lo) = N3.frac (1717077203472) 1099511627776 := root129_rdn_cert (1717077203472 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1717077203474 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26159843395358058759254183807389970571680743209846260013027115356070930404918892758497962037147271927411530427171677498952197225685206810261096513885729395861018902527 rfl
  have hInt17 : (5678573828606718905626175919212707071039639065947857600682746384876108250710880720960267435619320383358102008874614799064229720553047594944148080994542140301004370239203 : Int) * 1099511627776 ≤ (1717077203474 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3610052868012709692354030269455690142364286373366312136507718911215562070972344101557634586811208176079554878943042756849665604845549787914505700490914270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS000G012082E0AtanPositive.hi) = N3.frac (1717077203474) 1099511627776 := root129_rup_cert (1717077203474 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082E0AtanValue.lo = N3.frac (107317325217) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G012082E0AtanValue.hi = N3.frac (858538601737) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717077203472 : Int) * 68719476736 = (107317325217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082E0AtanPositive.lo) = q11EdgeS000G012082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717077203474 : Int) * 549755813888 = (858538601737 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082E0AtanPositive.hi) = q11EdgeS000G012082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082E0 : EV := ⟨⟨((-8902096883 : Rat) / 34359738368), ((-142433550001 : Rat) / 549755813888)⟩, ⟨((1930909147141 : Rat) / 2199023255552), ((1930909147351 : Rat) / 2199023255552)⟩, ⟨((107317325217 : Rat) / 68719476736), ((858538601737 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G012082E0AtU_exact : edge q11EdgeS000G012082E0U q11EdgeS000G012082Y = q11EdgeS000G012082E0 := by
  refine q11Edge082_exact q11EdgeS000G012082E0U q11EdgeS000G012082Y q11EdgeS000G012082E0LogArgument q11EdgeS000G012082E0AtanArgument q11EdgeS000G012082E0LogValue q11EdgeS000G012082E0AtanValue q11EdgeS000G012082E0
    q11EdgeS000G012082E0LogArgument_exact q11EdgeS000G012082E0AtanArgument_exact q11EdgeS000G012082E0LogValue_exact q11EdgeS000G012082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E0U = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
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
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (3007982741364239890681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007982741364239890681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082E0LogValue.lo = N3.frac (1930909147141) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G012082E0LogValue.hi = N3.frac (1930909147351) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930909147141 : Int) * (2199023255552 : Int) = (1930909147141 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.lo) = N3.frac (1930909147141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930909147351 : Int) * (2199023255552 : Int) = (1930909147351 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.hi) = N3.frac (1930909147351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082E0AtanValue.lo = N3.frac (107317325217) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G012082E0AtanValue.hi = N3.frac (858538601737) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930909147141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268114108411 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268114108411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007982741364239890681 : Int) * (-268114108411 : Int) * (2749031746812806802668194365440000 : Int) = (-806482610816548788088656422617891 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.lo) - (1 : Rat))) = N3.frac (-806482610816548788088656422617891) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268460131524688164323065856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (107317325217 : Int) * (268460131524688164323065856 : Int) = (9204042503115614612578125 : Int) * 250022980873182569 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082E0AtanValue.lo) = N3.frac (9204042503115614612578125) (268460131524688164323065856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268460131524688164323065856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-806482610816548788088656422617891 : Int) * 268460131524688164323065856 + (9204042503115614612578125 : Int) * 2749031746812806802668194365440000) * (2749031746812806802668194365440000 : Int) = (-712233215584644894455856422617891 : Int) * 2749031746812806802668194365440000 * 268460131524688164323065856 := rfl
  have hBridge57 : ((q11EdgeS000G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E0AtanValue.lo)) = N3.frac (-712233215584644894455856422617891) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930909147351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268114108201 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268114108201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007982741364239890681 : Int) * (-268114108201 : Int) * (2749031746812806802668194365440000 : Int) = (-806482610184872412402166045574881 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.hi) - (1 : Rat))) = N3.frac (-806482610184872412402166045574881) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (858538601737 : Int) * (2147681052197505314584526848 : Int) = (73632340025010681640703125 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082E0AtanValue.hi) = N3.frac (73632340025010681640703125) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-806482610184872412402166045574881 : Int) * 2147681052197505314584526848 + (73632340025010681640703125 : Int) * 2749031746812806802668194365440000) * (2749031746812806802668194365440000 : Int) = (-712233214952858739902066045574881 : Int) * 2749031746812806802668194365440000 * 2147681052197505314584526848 := rfl
  have hBridge77 : ((q11EdgeS000G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E0AtanValue.hi)) = N3.frac (-712233214952858739902066045574881) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749031746812806802668194365440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-284867100256 : Int) * 2749031746812806802668194365440000 ≤ (-712233215584644894455856422617891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2643004506352919593549264882499584 rfl
  have hInt80 : (-712233215584644894455856422617891 : Int) * 1099511627776 < ((-284867100256 : Int)+1) * 2749031746812806802668194365440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106027240459887209118929482940415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E0AtanValue.lo))) = N3.frac (-284867100256) 1099511627776 := root129_rdn_cert (-284867100256 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749031746812806802668194365440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-284867100002 : Int)-1) * 2749031746812806802668194365440000 < (-712233214952858739902066045574881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1794195762490370931740797088825343 rfl
  have hInt84 : (-712233214952858739902066045574881 : Int) * 1099511627776 ≤ (-284867100002 : Int) * 2749031746812806802668194365440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954835984322435870927397276614656 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E0AtanValue.hi))) = N3.frac (-284867100002) 1099511627776 := root129_rup_cert (-284867100002 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082E0.g.lo = N3.frac (-8902096883) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-284867100256 : Int) * 34359738368 = (-8902096883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E0AtanValue.lo))) = q11EdgeS000G012082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082E0.g.hi = N3.frac (-142433550001) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-284867100002 : Int) * 549755813888 = (-142433550001 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E0AtanValue.hi))) = q11EdgeS000G012082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082E0.l.lo = N3.frac (1930909147141) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930909147141 : Int) * 2199023255552 = (1930909147141 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.lo) = q11EdgeS000G012082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082E0.l.hi = N3.frac (1930909147351) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930909147351 : Int) * 2199023255552 = (1930909147351 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E0LogValue.hi) = q11EdgeS000G012082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082E0.a.lo = N3.frac (107317325217) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107317325217 : Int) * 68719476736 = (107317325217 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G012082E0AtanValue.lo = q11EdgeS000G012082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082E0.a.hi = N3.frac (858538601737) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (858538601737 : Int) * 549755813888 = (858538601737 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G012082E0AtanValue.hi = q11EdgeS000G012082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082E0_exact : edge (q11EdgeS000G012082X) q11EdgeS000G012082Y = q11EdgeS000G012082E0 := by
  rw [q11EdgeS000G012082E0U_exact]
  exact q11EdgeS000G012082E0AtU_exact

end Li2Lean.P0.Q11Data
end
