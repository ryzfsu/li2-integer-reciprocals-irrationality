/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G030.Coordinates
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
def q11EdgeS000G030082P05U : Rat := ((6123355050517390837 : Rat) / 4002189767345502500)
def q11EdgeS000G030082P05LogArgument : Rat := ((37541410510443036730403046978211560569 : Rat) / 16017522933845047429065206977506250000)
def q11EdgeS000G030082P05AtanArgument : Rat := ((6123355050517390837 : Rat) / 214320871000000000)
theorem q11EdgeS000G030082P05U_exact : q11EdgeS000G030082X - pinnedEdge 5 = q11EdgeS000G030082P05U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (28 : Int) * 8004379534691005000) * (4002189767345502500 : Int) = (6123355050517390837 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 5) = N3.frac (6123355050517390837) (4002189767345502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P05U = N3.frac (6123355050517390837) (4002189767345502500) := rfl
  have hInt9 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6123355050517390837 : Int) * 4002189767345502500 = (6123355050517390837 : Int) * 4002189767345502500 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 5) = q11EdgeS000G030082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P05LogArgument_exact : q11EdgeS000G030082P05U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P05LogArgument := by
  have hBridge1 : q11EdgeS000G030082P05U = N3.frac (6123355050517390837) (4002189767345502500) := rfl
  have hInt2 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6123355050517390837 : Int) * (6123355050517390837 : Int) * (16017522933845047429065206977506250000 : Int) = (37495477074696838089403046978211560569 : Int) * 4002189767345502500 * 4002189767345502500 := rfl
  have hBridge6 : (q11EdgeS000G030082P05U * q11EdgeS000G030082P05U) = N3.frac (37495477074696838089403046978211560569) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05U ^ 2) = (q11EdgeS000G030082P05U * q11EdgeS000G030082P05U) := pow_two q11EdgeS000G030082P05U
  have hBridge8 : (q11EdgeS000G030082P05U ^ 2) = N3.frac (37495477074696838089403046978211560569) (16017522933845047429065206977506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt10 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85728348400000 : Int) * (85728348400000 : Int) * (2562803669415207588650433116401 : Int) = (7349349719391782560000000000 : Int) * 1600875906938201 * 1600875906938201 := rfl
  have hBridge14 : (q11EdgeS000G030082Y * q11EdgeS000G030082Y) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G030082Y ^ 2) = (q11EdgeS000G030082Y * q11EdgeS000G030082Y) := pow_two q11EdgeS000G030082Y
  have hBridge16 : (q11EdgeS000G030082Y ^ 2) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := hBridge15.trans hBridge14
  have hInt17 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37495477074696838089403046978211560569 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 16017522933845047429065206977506250000) * (16017522933845047429065206977506250000 : Int) = (37541410510443036730403046978211560569 : Int) * 16017522933845047429065206977506250000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P05U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (37541410510443036730403046978211560569) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P05LogArgument = N3.frac (37541410510443036730403046978211560569) (16017522933845047429065206977506250000) := rfl
  have hInt23 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37541410510443036730403046978211560569 : Int) * 16017522933845047429065206977506250000 = (37541410510443036730403046978211560569 : Int) * 16017522933845047429065206977506250000 := rfl
  have hBridge26 : ((q11EdgeS000G030082P05U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P05AtanArgument_exact : q11EdgeS000G030082P05U / q11EdgeS000G030082Y = q11EdgeS000G030082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P05U = N3.frac (6123355050517390837) (4002189767345502500) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6123355050517390837 : Int) * 1600875906938201 * (214320871000000000 : Int) = (6123355050517390837 : Int) * 4002189767345502500 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P05U / q11EdgeS000G030082Y) = N3.frac (6123355050517390837) (214320871000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P05AtanArgument = N3.frac (6123355050517390837) (214320871000000000) := rfl
  have hInt10 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6123355050517390837 : Int) * 214320871000000000 = (6123355050517390837 : Int) * 214320871000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P05U / q11EdgeS000G030082Y) = q11EdgeS000G030082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P05LogK : Int := 1
def q11EdgeS000G030082P05LogDown : Rat := ((322125474315 : Rat) / 274877906944)
def q11EdgeS000G030082P05LogUp : Rat := ((1288501897261 : Rat) / 1099511627776)
def q11EdgeS000G030082P05LogY : Rat := ((47247567371 : Rat) / 597003381259)
theorem q11EdgeS000G030082P05LogK_exact : logRed q11EdgeS000G030082P05LogArgument = q11EdgeS000G030082P05LogK := by
  have hBridge1 : q11EdgeS000G030082P05LogArgument = N3.frac (37541410510443036730403046978211560569) (16017522933845047429065206977506250000) := rfl
  have hInt2 : (16017522933845047429065206977506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4487582956677827729399374415097188471 : Int) * 37541410510443036730403046978211560569 + (10517868129305580390085247347323908996 : Int) * 16017522933845047429065206977506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P05LogArgument.num = (37541410510443036730403046978211560569 : Int) ∧ q11EdgeS000G030082P05LogArgument.den = (16017522933845047429065206977506250000 : Nat) := N3.canonical hInt2 (-4487582956677827729399374415097188471) (10517868129305580390085247347323908996) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 37541410510443036730403046978211560569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37541410510443036730403046978211560569 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37541410510443036730403046978211560569 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16017522933845047429065206977506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16017522933845047429065206977506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16017522933845047429065206977506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32035045867690094858130413955012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37541410510443036730403046978211560569 : Int) * 1 * (32035045867690094858130413955012500000 : Int) = (37541410510443036730403046978211560569 : Int) * 16017522933845047429065206977506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P05LogArgument / pow2z (1 : Int)) = N3.frac (37541410510443036730403046978211560569) (32035045867690094858130413955012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (32035045867690094858130413955012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32035045867690094858130413955012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (37541410510443036730403046978211560569 : Int) * 3 ≤ (4 : Int) * 32035045867690094858130413955012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15515951939431269241312514885415318293 rfl
  have hBridge42 : (q11EdgeS000G030082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (32035045867690094858130413955012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32035045867690094858130413955012499999 rfl
  have hInt45 : (2 : Int) * 32035045867690094858130413955012500000 ≤ (37541410510443036730403046978211560569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48554139795948920474948313024609681707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37541410510443036730403046978211560569 : Int) - (Nat.log2 16017522933845047429065206977506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G030082P05LogDown_exact : rdn (q11EdgeS000G030082P05LogArgument / pow2z q11EdgeS000G030082P05LogK) = q11EdgeS000G030082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogArgument = N3.frac (37541410510443036730403046978211560569) (16017522933845047429065206977506250000) := rfl
  have hInt10 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32035045867690094858130413955012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37541410510443036730403046978211560569 : Int) * 1 * (32035045867690094858130413955012500000 : Int) = (37541410510443036730403046978211560569 : Int) * 16017522933845047429065206977506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P05LogArgument / pow2z q11EdgeS000G030082P05LogK) = N3.frac (37541410510443036730403046978211560569) (32035045867690094858130413955012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32035045867690094858130413955012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288501897260 : Int) * 32035045867690094858130413955012500000 ≤ (37541410510443036730403046978211560569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14448203959602134020804429506656764544 rfl
  have hInt18 : (37541410510443036730403046978211560569 : Int) * 1099511627776 < ((1288501897260 : Int)+1) * 32035045867690094858130413955012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17586841908087960837325984448355735455 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P05LogArgument / pow2z q11EdgeS000G030082P05LogK)) = N3.frac (1288501897260) 1099511627776 := root129_rdn_cert (1288501897260 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P05LogDown = N3.frac (322125474315) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288501897260 : Int) * 274877906944 = (322125474315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P05LogArgument / pow2z q11EdgeS000G030082P05LogK)) = q11EdgeS000G030082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P05LogUp_exact : rup (q11EdgeS000G030082P05LogArgument / pow2z q11EdgeS000G030082P05LogK) = q11EdgeS000G030082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogArgument = N3.frac (37541410510443036730403046978211560569) (16017522933845047429065206977506250000) := rfl
  have hInt10 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32035045867690094858130413955012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37541410510443036730403046978211560569 : Int) * 1 * (32035045867690094858130413955012500000 : Int) = (37541410510443036730403046978211560569 : Int) * 16017522933845047429065206977506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P05LogArgument / pow2z q11EdgeS000G030082P05LogK) = N3.frac (37541410510443036730403046978211560569) (32035045867690094858130413955012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32035045867690094858130413955012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288501897261 : Int)-1) * 32035045867690094858130413955012500000 < (37541410510443036730403046978211560569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14448203959602134020804429506656764543 rfl
  have hInt18 : (37541410510443036730403046978211560569 : Int) * 1099511627776 ≤ (1288501897261 : Int) * 32035045867690094858130413955012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17586841908087960837325984448355735456 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P05LogArgument / pow2z q11EdgeS000G030082P05LogK)) = N3.frac (1288501897261) 1099511627776 := root129_rup_cert (1288501897261 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P05LogUp = N3.frac (1288501897261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288501897261 : Int) * 1099511627776 = (1288501897261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P05LogArgument / pow2z q11EdgeS000G030082P05LogK)) = q11EdgeS000G030082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P05LogY_exact : logCoordinate q11EdgeS000G030082P05LogDown = q11EdgeS000G030082P05LogY := by
  have hBridge1 : q11EdgeS000G030082P05LogDown = N3.frac (322125474315) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((322125474315 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (47247567371 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P05LogDown - (1 : Rat)) = N3.frac (47247567371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((322125474315 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (597003381259 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P05LogDown + (1 : Rat)) = N3.frac (597003381259) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47247567371 : Int) * 274877906944 * (597003381259 : Int) = (47247567371 : Int) * 274877906944 * (597003381259 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P05LogDown - (1 : Rat)) / (q11EdgeS000G030082P05LogDown + (1 : Rat))) = N3.frac (47247567371) (597003381259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P05LogDown = ((q11EdgeS000G030082P05LogDown - (1 : Rat)) / (q11EdgeS000G030082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P05LogDown = N3.frac (47247567371) (597003381259) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt23 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47247567371 : Int) * 597003381259 = (47247567371 : Int) * 597003381259 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P05LogDown = q11EdgeS000G030082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P05LogH0 : Rat := ((19970104059182816624014868846640704369305344807625413551009162925566716819032802421699400482504767368121437666292169366668 : Rat) / 19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465)
def q11EdgeS000G030082P05LogH1 : Rat := ((18708227385211798339038828518322441844279453421735225889139137545789056840113817791979742768366083 : Rat) / 55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265)
def q11EdgeS000G030082P05LogH2 : Rat := ((31516796493118356589958469237841860698234176364985881674517360959872282208 : Rat) / 156878700820129046764343370231524232001508553988695988724098420224034318065)
def q11EdgeS000G030082P05LogH3 : Rat := ((12637572705094394216646861263592498505717164960959 : Rat) / 88031965405818091476796708707215896293555434596773)
def q11EdgeS000G030082P05LogH4 : Rat := ((3940634403183762691340660 : Rat) / 35284890686233212330083019)
def q11EdgeS000G030082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P05LogP1 : Rat := ((2232332622477183851641 : Rat) / 356413037234678912425081)
def q11EdgeS000G030082P05LogP2 : Rat := ((4983308937375861041647329493670939898392881 : Rat) / 127030253110848616849634500299012837364437856561)
def q11EdgeS000G030082P05LogP3 : Rat := ((11124403108786244231262266483056452667935511061811718141434567721 : Rat) / 45275238331927574823764320413138306493941862623000285346060150136806441)
def q11EdgeS000G030082P05LogP4 : Rat := ((24833367965330133344963804058616375021843591885648034377268672692334115480286631480161 : Rat) / 16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721)
def q11EdgeS000G030082P05LogP5 : Rat := ((55436337434986303840487135590935289095069202714143231435221936383163857442974795963003603528526786858794201 : Rat) / 5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401)
def q11EdgeS000G030082P05LogP6 : Rat := ((123752344526773055204420236045668055176917756422285823885915686679754642534282544032268607914796811176632112848446302426135133841 : Rat) / 2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481)
theorem q11EdgeS000G030082P05LogH6_exact : hsum (q11EdgeS000G030082P05LogY ^ 2) 6 0 = q11EdgeS000G030082P05LogH6 := by
  have hBridge1 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt2 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge6 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge8 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P05LogH5_exact : hsum (q11EdgeS000G030082P05LogY ^ 2) 5 1 = q11EdgeS000G030082P05LogH5 := by
  have hBridge1 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt2 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge6 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge8 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2232332622477183851641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 356413037234678912425081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH6)) = q11EdgeS000G030082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 5 0 q11EdgeS000G030082P05LogH6 q11EdgeS000G030082P05LogH5 q11EdgeS000G030082P05LogH6_exact hBridge32
theorem q11EdgeS000G030082P05LogH4_exact : hsum (q11EdgeS000G030082P05LogY ^ 2) 4 2 = q11EdgeS000G030082P05LogH4 := by
  have hBridge1 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt2 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge6 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge8 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogH4 = N3.frac (3940634403183762691340660) (35284890686233212330083019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3920543409581468036675891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2232332622477183851641 : Int) * (1 : Int) * (3920543409581468036675891 : Int) = (2232332622477183851641 : Int) * 356413037234678912425081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH5) = N3.frac (2232332622477183851641) (3920543409581468036675891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3920543409581468036675891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35284890686233212330083019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3920543409581468036675891 + (2232332622477183851641 : Int) * 9) * (35284890686233212330083019 : Int) = (3940634403183762691340660 : Int) * 9 * 3920543409581468036675891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH5)) = N3.frac (3940634403183762691340660) (35284890686233212330083019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35284890686233212330083019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35284890686233212330083019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3940634403183762691340660 : Int) * 35284890686233212330083019 = (3940634403183762691340660 : Int) * 35284890686233212330083019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH5)) = q11EdgeS000G030082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 4 1 q11EdgeS000G030082P05LogH5 q11EdgeS000G030082P05LogH4 q11EdgeS000G030082P05LogH5_exact hBridge32
theorem q11EdgeS000G030082P05LogH3_exact : hsum (q11EdgeS000G030082P05LogY ^ 2) 3 3 = q11EdgeS000G030082P05LogH3 := by
  have hBridge1 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt2 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge6 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge8 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogH3 = N3.frac (12637572705094394216646861263592498505717164960959) (88031965405818091476796708707215896293555434596773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P05LogH4 = N3.frac (3940634403183762691340660) (35284890686233212330083019) := rfl
  have hInt19 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35284890686233212330083019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12575995057974013068113815529602270899079347799539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2232332622477183851641 : Int) * (3940634403183762691340660 : Int) * (12575995057974013068113815529602270899079347799539 : Int) = (8796806731483021219006533427175372376831023060 : Int) * 356413037234678912425081 * 35284890686233212330083019 := rfl
  have hBridge23 : ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH4) = N3.frac (8796806731483021219006533427175372376831023060) (12575995057974013068113815529602270899079347799539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12575995057974013068113815529602270899079347799539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88031965405818091476796708707215896293555434596773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12575995057974013068113815529602270899079347799539 + (8796806731483021219006533427175372376831023060 : Int) * 7) * (88031965405818091476796708707215896293555434596773 : Int) = (12637572705094394216646861263592498505717164960959 : Int) * 7 * 12575995057974013068113815529602270899079347799539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH4)) = N3.frac (12637572705094394216646861263592498505717164960959) (88031965405818091476796708707215896293555434596773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88031965405818091476796708707215896293555434596773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88031965405818091476796708707215896293555434596773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12637572705094394216646861263592498505717164960959 : Int) * 88031965405818091476796708707215896293555434596773 = (12637572705094394216646861263592498505717164960959 : Int) * 88031965405818091476796708707215896293555434596773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH4)) = q11EdgeS000G030082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 3 2 q11EdgeS000G030082P05LogH4 q11EdgeS000G030082P05LogH3 q11EdgeS000G030082P05LogH4_exact hBridge32
theorem q11EdgeS000G030082P05LogH2_exact : hsum (q11EdgeS000G030082P05LogY ^ 2) 2 4 = q11EdgeS000G030082P05LogH2 := by
  have hBridge1 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt2 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge6 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge8 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogH2 = N3.frac (31516796493118356589958469237841860698234176364985881674517360959872282208) (156878700820129046764343370231524232001508553988695988724098420224034318065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P05LogH3 = N3.frac (12637572705094394216646861263592498505717164960959) (88031965405818091476796708707215896293555434596773) := rfl
  have hInt19 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88031965405818091476796708707215896293555434596773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31375740164025809352868674046304846400301710797739197744819684044806863613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2232332622477183851641 : Int) * (12637572705094394216646861263592498505717164960959 : Int) * (31375740164025809352868674046304846400301710797739197744819684044806863613 : Int) = (28211265818509447417959038307402859586493113449336785939535383013083719 : Int) * 356413037234678912425081 * 88031965405818091476796708707215896293555434596773 := rfl
  have hBridge23 : ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH3) = N3.frac (28211265818509447417959038307402859586493113449336785939535383013083719) (31375740164025809352868674046304846400301710797739197744819684044806863613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31375740164025809352868674046304846400301710797739197744819684044806863613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156878700820129046764343370231524232001508553988695988724098420224034318065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31375740164025809352868674046304846400301710797739197744819684044806863613 + (28211265818509447417959038307402859586493113449336785939535383013083719 : Int) * 5) * (156878700820129046764343370231524232001508553988695988724098420224034318065 : Int) = (31516796493118356589958469237841860698234176364985881674517360959872282208 : Int) * 5 * 31375740164025809352868674046304846400301710797739197744819684044806863613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH3)) = N3.frac (31516796493118356589958469237841860698234176364985881674517360959872282208) (156878700820129046764343370231524232001508553988695988724098420224034318065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156878700820129046764343370231524232001508553988695988724098420224034318065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156878700820129046764343370231524232001508553988695988724098420224034318065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31516796493118356589958469237841860698234176364985881674517360959872282208 : Int) * 156878700820129046764343370231524232001508553988695988724098420224034318065 = (31516796493118356589958469237841860698234176364985881674517360959872282208 : Int) * 156878700820129046764343370231524232001508553988695988724098420224034318065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH3)) = q11EdgeS000G030082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 2 3 q11EdgeS000G030082P05LogH3 q11EdgeS000G030082P05LogH2 q11EdgeS000G030082P05LogH3_exact hBridge32
theorem q11EdgeS000G030082P05LogH1_exact : hsum (q11EdgeS000G030082P05LogY ^ 2) 1 5 = q11EdgeS000G030082P05LogH1 := by
  have hBridge1 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt2 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge6 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge8 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogH1 = N3.frac (18708227385211798339038828518322441844279453421735225889139137545789056840113817791979742768366083) (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P05LogH2 = N3.frac (31516796493118356589958469237841860698234176364985881674517360959872282208) (156878700820129046764343370231524232001508553988695988724098420224034318065) := rfl
  have hInt19 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156878700820129046764343370231524232001508553988695988724098420224034318065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2232332622477183851641 : Int) * (31516796493118356589958469237841860698234176364985881674517360959872282208 : Int) * (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 : Int) = (70355972967562612264764747453294339368989642493304928116682342604104601549063129843450355903328 : Int) * 356413037234678912425081 * 156878700820129046764343370231524232001508553988695988724098420224034318065 := rfl
  have hBridge23 : ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH2) = N3.frac (70355972967562612264764747453294339368989642493304928116682342604104601549063129843450355903328) (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 + (70355972967562612264764747453294339368989642493304928116682342604104601549063129843450355903328 : Int) * 3) * (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 : Int) = (18708227385211798339038828518322441844279453421735225889139137545789056840113817791979742768366083 : Int) * 3 * 55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH2)) = N3.frac (18708227385211798339038828518322441844279453421735225889139137545789056840113817791979742768366083) (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18708227385211798339038828518322441844279453421735225889139137545789056840113817791979742768366083 : Int) * 55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 = (18708227385211798339038828518322441844279453421735225889139137545789056840113817791979742768366083 : Int) * 55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH2)) = q11EdgeS000G030082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 1 4 q11EdgeS000G030082P05LogH2 q11EdgeS000G030082P05LogH1 q11EdgeS000G030082P05LogH2_exact hBridge32
theorem q11EdgeS000G030082P05LogH0_exact : hsum (q11EdgeS000G030082P05LogY ^ 2) 0 6 = q11EdgeS000G030082P05LogH0 := by
  have hBridge1 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt2 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge6 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge8 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P05LogH0 = N3.frac (19970104059182816624014868846640704369305344807625413551009162925566716819032802421699400482504767368121437666292169366668) (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P05LogH1 = N3.frac (18708227385211798339038828518322441844279453421735225889139137545789056840113817791979742768366083) (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265) := rfl
  have hInt19 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2232332622477183851641 : Int) * (18708227385211798339038828518322441844279453421735225889139137545789056840113817791979742768366083 : Int) * (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 : Int) = (41762986300729321812572793162093826209908483896890565725006124075876522838654811793474578031794364492116969578248292203 : Int) * 356413037234678912425081 * 55913614236732707180322191312607442514731391337725762883067365609554856715694263986408877237388265 := rfl
  have hBridge23 : ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH1) = N3.frac (41762986300729321812572793162093826209908483896890565725006124075876522838654811793474578031794364492116969578248292203) (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 + (41762986300729321812572793162093826209908483896890565725006124075876522838654811793474578031794364492116969578248292203 : Int) * 1) * (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 : Int) = (19970104059182816624014868846640704369305344807625413551009162925566716819032802421699400482504767368121437666292169366668 : Int) * 1 * 19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH1)) = N3.frac (19970104059182816624014868846640704369305344807625413551009162925566716819032802421699400482504767368121437666292169366668) (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19970104059182816624014868846640704369305344807625413551009162925566716819032802421699400482504767368121437666292169366668 : Int) * 19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 = (19970104059182816624014868846640704369305344807625413551009162925566716819032802421699400482504767368121437666292169366668 : Int) * 19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P05LogY ^ 2) * q11EdgeS000G030082P05LogH1)) = q11EdgeS000G030082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 0 5 q11EdgeS000G030082P05LogH1 q11EdgeS000G030082P05LogH0 q11EdgeS000G030082P05LogH1_exact hBridge32
theorem q11EdgeS000G030082P05LogP0_exact : (q11EdgeS000G030082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P05LogP0 := by
  have hBridge1 : q11EdgeS000G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P05LogP1_exact : (q11EdgeS000G030082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P05LogP1 := by
  have hBridge1 : q11EdgeS000G030082P05LogP1 = N3.frac (2232332622477183851641) (356413037234678912425081) := rfl
  have hBridge2 : q11EdgeS000G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt4 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge8 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge10 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2232332622477183851641 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 1 * 356413037234678912425081 := rfl
  have hBridge15 : (q11EdgeS000G030082P05LogP0 * (q11EdgeS000G030082P05LogY ^ 2)) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2232332622477183851641 : Int) * 356413037234678912425081 = (2232332622477183851641 : Int) * 356413037234678912425081 := rfl
  have hBridge19 : (q11EdgeS000G030082P05LogP0 * (q11EdgeS000G030082P05LogY ^ 2)) = q11EdgeS000G030082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 0 q11EdgeS000G030082P05LogP0 q11EdgeS000G030082P05LogP1 q11EdgeS000G030082P05LogP0_exact hBridge19
theorem q11EdgeS000G030082P05LogP2_exact : (q11EdgeS000G030082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P05LogP2 := by
  have hBridge1 : q11EdgeS000G030082P05LogP2 = N3.frac (4983308937375861041647329493670939898392881) (127030253110848616849634500299012837364437856561) := rfl
  have hBridge2 : q11EdgeS000G030082P05LogP1 = N3.frac (2232332622477183851641) (356413037234678912425081) := rfl
  have hBridge3 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt4 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge8 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge10 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge9.trans hBridge8
  have hInt11 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127030253110848616849634500299012837364437856561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2232332622477183851641 : Int) * (2232332622477183851641 : Int) * (127030253110848616849634500299012837364437856561 : Int) = (4983308937375861041647329493670939898392881 : Int) * 356413037234678912425081 * 356413037234678912425081 := rfl
  have hBridge15 : (q11EdgeS000G030082P05LogP1 * (q11EdgeS000G030082P05LogY ^ 2)) = N3.frac (4983308937375861041647329493670939898392881) (127030253110848616849634500299012837364437856561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127030253110848616849634500299012837364437856561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127030253110848616849634500299012837364437856561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4983308937375861041647329493670939898392881 : Int) * 127030253110848616849634500299012837364437856561 = (4983308937375861041647329493670939898392881 : Int) * 127030253110848616849634500299012837364437856561 := rfl
  have hBridge19 : (q11EdgeS000G030082P05LogP1 * (q11EdgeS000G030082P05LogY ^ 2)) = q11EdgeS000G030082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 1 q11EdgeS000G030082P05LogP1 q11EdgeS000G030082P05LogP2 q11EdgeS000G030082P05LogP1_exact hBridge19
theorem q11EdgeS000G030082P05LogP3_exact : (q11EdgeS000G030082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P05LogP3 := by
  have hBridge1 : q11EdgeS000G030082P05LogP3 = N3.frac (11124403108786244231262266483056452667935511061811718141434567721) (45275238331927574823764320413138306493941862623000285346060150136806441) := rfl
  have hBridge2 : q11EdgeS000G030082P05LogP2 = N3.frac (4983308937375861041647329493670939898392881) (127030253110848616849634500299012837364437856561) := rfl
  have hBridge3 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt4 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge8 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge10 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge9.trans hBridge8
  have hInt11 : (127030253110848616849634500299012837364437856561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45275238331927574823764320413138306493941862623000285346060150136806441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4983308937375861041647329493670939898392881 : Int) * (2232332622477183851641 : Int) * (45275238331927574823764320413138306493941862623000285346060150136806441 : Int) = (11124403108786244231262266483056452667935511061811718141434567721 : Int) * 127030253110848616849634500299012837364437856561 * 356413037234678912425081 := rfl
  have hBridge15 : (q11EdgeS000G030082P05LogP2 * (q11EdgeS000G030082P05LogY ^ 2)) = N3.frac (11124403108786244231262266483056452667935511061811718141434567721) (45275238331927574823764320413138306493941862623000285346060150136806441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45275238331927574823764320413138306493941862623000285346060150136806441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45275238331927574823764320413138306493941862623000285346060150136806441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11124403108786244231262266483056452667935511061811718141434567721 : Int) * 45275238331927574823764320413138306493941862623000285346060150136806441 = (11124403108786244231262266483056452667935511061811718141434567721 : Int) * 45275238331927574823764320413138306493941862623000285346060150136806441 := rfl
  have hBridge19 : (q11EdgeS000G030082P05LogP2 * (q11EdgeS000G030082P05LogY ^ 2)) = q11EdgeS000G030082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 2 q11EdgeS000G030082P05LogP2 q11EdgeS000G030082P05LogP3 q11EdgeS000G030082P05LogP2_exact hBridge19
theorem q11EdgeS000G030082P05LogP4_exact : (q11EdgeS000G030082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P05LogP4 := by
  have hBridge1 : q11EdgeS000G030082P05LogP4 = N3.frac (24833367965330133344963804058616375021843591885648034377268672692334115480286631480161) (16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721) := rfl
  have hBridge2 : q11EdgeS000G030082P05LogP3 = N3.frac (11124403108786244231262266483056452667935511061811718141434567721) (45275238331927574823764320413138306493941862623000285346060150136806441) := rfl
  have hBridge3 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt4 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge8 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge10 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge9.trans hBridge8
  have hInt11 : (45275238331927574823764320413138306493941862623000285346060150136806441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11124403108786244231262266483056452667935511061811718141434567721 : Int) * (2232332622477183851641 : Int) * (16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721 : Int) = (24833367965330133344963804058616375021843591885648034377268672692334115480286631480161 : Int) * 45275238331927574823764320413138306493941862623000285346060150136806441 * 356413037234678912425081 := rfl
  have hBridge15 : (q11EdgeS000G030082P05LogP3 * (q11EdgeS000G030082P05LogY ^ 2)) = N3.frac (24833367965330133344963804058616375021843591885648034377268672692334115480286631480161) (16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24833367965330133344963804058616375021843591885648034377268672692334115480286631480161 : Int) * 16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721 = (24833367965330133344963804058616375021843591885648034377268672692334115480286631480161 : Int) * 16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721 := rfl
  have hBridge19 : (q11EdgeS000G030082P05LogP3 * (q11EdgeS000G030082P05LogY ^ 2)) = q11EdgeS000G030082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 3 q11EdgeS000G030082P05LogP3 q11EdgeS000G030082P05LogP4 q11EdgeS000G030082P05LogP3_exact hBridge19
theorem q11EdgeS000G030082P05LogP5_exact : (q11EdgeS000G030082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P05LogP5 := by
  have hBridge1 : q11EdgeS000G030082P05LogP5 = N3.frac (55436337434986303840487135590935289095069202714143231435221936383163857442974795963003603528526786858794201) (5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401) := rfl
  have hBridge2 : q11EdgeS000G030082P05LogP4 = N3.frac (24833367965330133344963804058616375021843591885648034377268672692334115480286631480161) (16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721) := rfl
  have hBridge3 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt4 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge8 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge10 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge9.trans hBridge8
  have hInt11 : (16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24833367965330133344963804058616375021843591885648034377268672692334115480286631480161 : Int) * (2232332622477183851641 : Int) * (5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401 : Int) = (55436337434986303840487135590935289095069202714143231435221936383163857442974795963003603528526786858794201 : Int) * 16136685205406264698505682918501426411177890717958373126426368141285672933822298408776010746721 * 356413037234678912425081 := rfl
  have hBridge15 : (q11EdgeS000G030082P05LogP4 * (q11EdgeS000G030082P05LogY ^ 2)) = N3.frac (55436337434986303840487135590935289095069202714143231435221936383163857442974795963003603528526786858794201) (5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55436337434986303840487135590935289095069202714143231435221936383163857442974795963003603528526786858794201 : Int) * 5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401 = (55436337434986303840487135590935289095069202714143231435221936383163857442974795963003603528526786858794201 : Int) * 5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401 := rfl
  have hBridge19 : (q11EdgeS000G030082P05LogP4 * (q11EdgeS000G030082P05LogY ^ 2)) = q11EdgeS000G030082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 4 q11EdgeS000G030082P05LogP4 q11EdgeS000G030082P05LogP5 q11EdgeS000G030082P05LogP4_exact hBridge19
theorem q11EdgeS000G030082P05LogP6_exact : (q11EdgeS000G030082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P05LogP6 := by
  have hBridge1 : q11EdgeS000G030082P05LogP6 = N3.frac (123752344526773055204420236045668055176917756422285823885915686679754642534282544032268607914796811176632112848446302426135133841) (2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481) := rfl
  have hBridge2 : q11EdgeS000G030082P05LogP5 = N3.frac (55436337434986303840487135590935289095069202714143231435221936383163857442974795963003603528526786858794201) (5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401) := rfl
  have hBridge3 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hInt4 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge8 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge10 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge9.trans hBridge8
  have hInt11 : (5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55436337434986303840487135590935289095069202714143231435221936383163857442974795963003603528526786858794201 : Int) * (2232332622477183851641 : Int) * (2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481 : Int) = (123752344526773055204420236045668055176917756422285823885915686679754642534282544032268607914796811176632112848446302426135133841 : Int) * 5751324984958755354170936811970738973476316399344451078004085656995913505395136395355245571276471285318707271778909401 * 356413037234678912425081 := rfl
  have hBridge15 : (q11EdgeS000G030082P05LogP5 * (q11EdgeS000G030082P05LogY ^ 2)) = N3.frac (123752344526773055204420236045668055176917756422285823885915686679754642534282544032268607914796811176632112848446302426135133841) (2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123752344526773055204420236045668055176917756422285823885915686679754642534282544032268607914796811176632112848446302426135133841 : Int) * 2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481 = (123752344526773055204420236045668055176917756422285823885915686679754642534282544032268607914796811176632112848446302426135133841 : Int) * 2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481 := rfl
  have hBridge19 : (q11EdgeS000G030082P05LogP5 * (q11EdgeS000G030082P05LogY ^ 2)) = q11EdgeS000G030082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05LogY ^ 2) 5 q11EdgeS000G030082P05LogP5 q11EdgeS000G030082P05LogP6 q11EdgeS000G030082P05LogP5_exact hBridge19
def q11EdgeS000G030082P05LogPositive : QI := ⟨((468260725431 : Rat) / 549755813888), ((58532590679 : Rat) / 68719476736)⟩
theorem q11EdgeS000G030082P05LogPositive_exact : logPos q11EdgeS000G030082P05LogArgument q11EdgeS000G030082P05LogK = q11EdgeS000G030082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P05LogArgument q11EdgeS000G030082P05LogK q11EdgeS000G030082P05LogDown q11EdgeS000G030082P05LogUp q11EdgeS000G030082P05LogY q11EdgeS000G030082P05LogH0 q11EdgeS000G030082P05LogP6 q11EdgeS000G030082P05LogPositive
    q11EdgeS000G030082P05LogDown_exact q11EdgeS000G030082P05LogUp_exact q11EdgeS000G030082P05LogY_exact q11EdgeS000G030082P05LogH0_exact q11EdgeS000G030082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P05LogDown = N3.frac (322125474315) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G030082P05LogUp = N3.frac (1288501897261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P05LogY = N3.frac (47247567371) (597003381259) := rfl
  have hBridge7 : q11EdgeS000G030082P05LogH0 = N3.frac (19970104059182816624014868846640704369305344807625413551009162925566716819032802421699400482504767368121437666292169366668) (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465) := rfl
  have hBridge8 : q11EdgeS000G030082P05LogP6 = N3.frac (123752344526773055204420236045668055176917756422285823885915686679754642534282544032268607914796811176632112848446302426135133841) (2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (322125474315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322125474314 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (597003381259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597003381258 rfl
  have hInt15 : (0 : Int) * 597003381259 ≤ (47247567371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47247567371 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G030082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47247567371 : Int) * (19970104059182816624014868846640704369305344807625413551009162925566716819032802421699400482504767368121437666292169366668 : Int) * (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 : Int) = (943538836942120699648681292337385746719648343268666761283041770364028911262531147478174376607453903053999983847516287921388731789828 : Int) * 597003381259 * 19928341072882087302202296053478610543095436323728522985284156801490840296194147609905925904472973003629320696713921074465 := rfl
  have hBridge21 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0) = N3.frac (943538836942120699648681292337385746719648343268666761283041770364028911262531147478174376607453903053999983847516287921388731789828) (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (943538836942120699648681292337385746719648343268666761283041770364028911262531147478174376607453903053999983847516287921388731789828 : Int) * (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 : Int) = (1887077673884241399297362584674771493439296686537333522566083540728057822525062294956348753214907806107999967695032575842777463579656 : Int) * 1 * 11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) = N3.frac (1887077673884241399297362584674771493439296686537333522566083540728057822525062294956348753214907806107999967695032575842777463579656) (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1223765713053981828554971605129011080124014689266565509500833410787732427670944503225550619625813591405466681406446894841543331806500015426892663855659579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47247567371 : Int) * (123752344526773055204420236045668055176917756422285823885915686679754642534282544032268607914796811176632112848446302426135133841 : Int) * (1223765713053981828554971605129011080124014689266565509500833410787732427670944503225550619625813591405466681406446894841543331806500015426892663855659579 : Int) = (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011 : Int) * 597003381259 * 2049847206012844007993390253611851830431333964564013101759559410991018391274857352751512416079887955677717846770314978380385005568302299086481 := rfl
  have hBridge31 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) = N3.frac (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011) (1223765713053981828554971605129011080124014689266565509500833410787732427670944503225550619625813591405466681406446894841543331806500015426892663855659579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (597003381259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47247567371 : Int) * (47247567371 : Int) * (356413037234678912425081 : Int) = (2232332622477183851641 : Int) * 597003381259 * 597003381259 := rfl
  have hBridge36 : (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) = N3.frac (2232332622477183851641) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G030082P05LogY ^ 2) = (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogY) := pow_two q11EdgeS000G030082P05LogY
  have hBridge38 : (q11EdgeS000G030082P05LogY ^ 2) = N3.frac (2232332622477183851641) (356413037234678912425081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 356413037234678912425081 - (2232332622477183851641 : Int) * 1) * (356413037234678912425081 : Int) = (354180704612201728573440 : Int) * 1 * 356413037234678912425081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2)) = N3.frac (354180704612201728573440) (356413037234678912425081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1223765713053981828554971605129011080124014689266565509500833410787732427670944503225550619625813591405466681406446894841543331806500015426892663855659579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356413037234678912425081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1216100864021760042334072158479893313674265033832303408307802438248391067307386904935185244477431718536263635282024022573369463275194249366646977158184960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (354180704612201728573440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011 : Int) * 356413037234678912425081 * (1216100864021760042334072158479893313674265033832303408307802438248391067307386904935185244477431718536263635282024022573369463275194249366646977158184960 : Int) = (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011 : Int) * 1223765713053981828554971605129011080124014689266565509500833410787732427670944503225550619625813591405466681406446894841543331806500015426892663855659579 * (354180704612201728573440 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))) = N3.frac (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011) (1216100864021760042334072158479893313674265033832303408307802438248391067307386904935185244477431718536263635282024022573369463275194249366646977158184960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1216100864021760042334072158479893313674265033832303408307802438248391067307386904935185244477431718536263635282024022573369463275194249366646977158184960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011 : Int) * (608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480 : Int) = (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011 : Int) * 1 * 1216100864021760042334072158479893313674265033832303408307802438248391067307386904935185244477431718536263635282024022573369463275194249366646977158184960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2)))) = N3.frac (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011) (608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G030082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G030082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G030082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G030082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288501897261 : Int) * 274877906944 - (322125474315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G030082P05LogUp - q11EdgeS000G030082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288501897260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (322125474315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1288501897260 : Int) = (1 : Int) * 1099511627776 * (322125474315 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G030082P05LogUp - q11EdgeS000G030082P05LogDown) / q11EdgeS000G030082P05LogDown) = N3.frac (1) (1288501897260) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1887077673884241399297362584674771493439296686537333522566083540728057822525062294956348753214907806107999967695032575842777463579656 : Int) * 608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480 - (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011 : Int) * 11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435) * (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) = (22278883339807824250750763415905755607744504467281210950482073242653875986900088725912107038423518951586941408761724134267380057714899939161725650221233347 : Int) * 11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 * 608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) = N3.frac (22278883339807824250750763415905755607744504467281210950482073242653875986900088725912107038423518951586941408761724134267380057714899939161725650221233347) (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G030082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22278883339807824250750763415905755607744504467281210950482073242653875986900088725912107038423518951586941408761724134267380057714899939161725650221233347 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880) * (13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 : Int) = (11409577710848999901704373458365725768826440758599434466746826982836244916041926326383307180650416978809375902448853958723159115255735113649326677588084797175929757522771 : Int) * 140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) + ((q11EdgeS000G030082P05LogK : Rat) * L2.lo)) = N3.frac (11409577710848999901704373458365725768826440758599434466746826982836244916041926326383307180650416978809375902448853958723159115255735113649326677588084797175929757522771) (13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1887077673884241399297362584674771493439296686537333522566083540728057822525062294956348753214907806107999967695032575842777463579656 : Int) * 608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480 + (5846997235347913038998347279563424069673967020688117389868042424427434774888536676313885050422746163843891532689041386554660487302749502011 : Int) * 11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435) * (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) = (22278883339810525563473494151729772844187662769201400323245631152887995022500174200778105542367975966480236717489420012155482394835488192306859520491162429 : Int) * 11897287003393213871628400101160081983261181821597856756196542309412774108945075192241191087871482715546929734611480531671663324451435 * 608050432010880021167036079239946656837132516916151704153901219124195533653693452467592622238715859268131817641012011286684731637597124683323488579092480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) = N3.frac (22278883339810525563473494151729772844187662769201400323245631152887995022500174200778105542367975966480236717489420012155482394835488192306859520491162429) (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288501897260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((22278883339810525563473494151729772844187662769201400323245631152887995022500174200778105542367975966480236717489420012155482394835488192306859520491162429 : Int) * 1288501897260 + (1 : Int) * 140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880) * (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) = (22278883339919535608466986833557991555012805475929476259992452488848649517576884980004888772257974534302092035919933791277330433554785229508868161483737917 : Int) * 140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 * 1288501897260 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) + ((q11EdgeS000G030082P05LogUp - q11EdgeS000G030082P05LogDown) / q11EdgeS000G030082P05LogDown)) = N3.frac (22278883339919535608466986833557991555012805475929476259992452488848649517576884980004888772257974534302092035919933791277330433554785229508868161483737917) (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G030082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((22278883339919535608466986833557991555012805475929476259992452488848649517576884980004888772257974534302092035919933791277330433554785229508868161483737917 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880) * (13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 : Int) = (11409577710859653526988252077316259562481634692367963689925667320360888296620572741684675026386773596759354208541626730606254744539159401917832411485369257796986097345709 : Int) * 140459649794513284889585334304427677729377611407631043659551181617689168274003187520013895737143363490938449875073774607224173008284935801847725861770362880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) + ((q11EdgeS000G030082P05LogUp - q11EdgeS000G030082P05LogDown) / q11EdgeS000G030082P05LogDown)) + ((q11EdgeS000G030082P05LogK : Rat) * L2.hi)) = N3.frac (11409577710859653526988252077316259562481634692367963689925667320360888296620572741684675026386773596759354208541626730606254744539159401917832411485369257796986097345709) (13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936521450862 : Int) * 13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 ≤ (11409577710848999901704373458365725768826440758599434466746826982836244916041926326383307180650416978809375902448853958723159115255735113649326677588084797175929757522771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7794992105270880066203480591039977698798038012493795872075823663366322003219362044284291181565499103241378375416638459223441857790952340360722680169335540098923596087296 rfl
  have hInt114 : (11409577710848999901704373458365725768826440758599434466746826982836244916041926326383307180650416978809375902448853958723159115255735113649326677588084797175929757522771 : Int) * 1099511627776 < ((936521450862 : Int)+1) * 13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5600283944773492958697464529240066640322599061750802865598048484927093855431149460843987144196616708196080604673862811759698420861709536493956986518664459901076403912703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) + ((q11EdgeS000G030082P05LogK : Rat) * L2.lo))) = N3.frac (936521450862) 1099511627776 := root129_rdn_cert (936521450862 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936521450864 : Int)-1) * 13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 < (11409577710859653526988252077316259562481634692367963689925667320360888296620572741684675026386773596759354208541626730606254744539159401917832411485369257796986097345709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6113500932819437454406787756678716354473701117040725806131849409003891019323124204083939201614170767755688277800137319529193228497290496098780697049163639422095598813183 rfl
  have hInt118 : (11409577710859653526988252077316259562481634692367963689925667320360888296620572741684675026386773596759354208541626730606254744539159401917832411485369257796986097345709 : Int) * 1099511627776 ≤ (936521450864 : Int) * 13395276050044373024900945120280044339120637074244598737673872148293415858650511505128278325762115811437458980090501270983140278652661876854679666688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7281775117224935570494157363601327984646935957203872931542022739289524839327387301044339124147945043681770702290363951453947050155371380755898969638836360577904401186816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) + ((q11EdgeS000G030082P05LogUp - q11EdgeS000G030082P05LogDown) / q11EdgeS000G030082P05LogDown)) + ((q11EdgeS000G030082P05LogK : Rat) * L2.hi))) = N3.frac (936521450864) 1099511627776 := root129_rup_cert (936521450864 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G030082P05LogPositive.lo = N3.frac (468260725431) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G030082P05LogPositive.hi = N3.frac (58532590679) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936521450862 : Int) * 549755813888 = (468260725431 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) + ((q11EdgeS000G030082P05LogK : Rat) * L2.lo))) = q11EdgeS000G030082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936521450864 : Int) * 68719476736 = (58532590679 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P05LogY * q11EdgeS000G030082P05LogP6) / ((1 : Rat) - (q11EdgeS000G030082P05LogY ^ 2))))) + ((q11EdgeS000G030082P05LogUp - q11EdgeS000G030082P05LogDown) / q11EdgeS000G030082P05LogDown)) + ((q11EdgeS000G030082P05LogK : Rat) * L2.hi))) = q11EdgeS000G030082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G030082P05LogValue : QI := ⟨((468260725431 : Rat) / 549755813888), ((58532590679 : Rat) / 68719476736)⟩
theorem q11EdgeS000G030082P05LogValue_exact : logI q11EdgeS000G030082P05LogArgument = q11EdgeS000G030082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P05LogArgument q11EdgeS000G030082P05LogK q11EdgeS000G030082P05LogPositive q11EdgeS000G030082P05LogValue q11EdgeS000G030082P05LogK_exact q11EdgeS000G030082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P05LogArgument = N3.frac (37541410510443036730403046978211560569) (16017522933845047429065206977506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16017522933845047429065206977506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16017522933845047429065206977506249999 rfl
  have hInt7 : (0 : Int) * 16017522933845047429065206977506250000 < (37541410510443036730403046978211560569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37541410510443036730403046978211560568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P05LogPositive.lo = N3.frac (468260725431) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G030082P05LogPositive.hi = N3.frac (58532590679) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G030082P05LogValue.lo = N3.frac (468260725431) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G030082P05LogValue.hi = N3.frac (58532590679) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468260725431 : Int) * 549755813888 = (468260725431 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G030082P05LogPositive.lo = q11EdgeS000G030082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58532590679 : Int) * 68719476736 = (58532590679 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G030082P05LogPositive.hi = q11EdgeS000G030082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P05AtanMagnitude : Rat := ((6123355050517390837 : Rat) / 214320871000000000)
def q11EdgeS000G030082P05AtanReduced : Rat := ((214320871000000000 : Rat) / 6123355050517390837)
def q11EdgeS000G030082P05AtanRatio : Rat := ((214320871000000000 : Rat) / 6123355050517390837)
def q11EdgeS000G030082P05AtanDown : Rat := ((38483525419 : Rat) / 1099511627776)
def q11EdgeS000G030082P05AtanUp : Rat := ((9620881355 : Rat) / 274877906944)
def q11EdgeS000G030082P05AtanIndex : Nat := 0
theorem q11EdgeS000G030082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P05AtanArgument = q11EdgeS000G030082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P05AtanArgument = N3.frac (6123355050517390837) (214320871000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (214320871000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214320870999999999 rfl
  have hInt5 : (0 : Int) * 214320871000000000 ≤ (6123355050517390837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6123355050517390837 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P05AtanMagnitude = N3.frac (6123355050517390837) (214320871000000000) := rfl
  have hInt8 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6123355050517390837 : Int) * 214320871000000000 = (6123355050517390837 : Int) * 214320871000000000 := rfl
  have hBridge11 : q11EdgeS000G030082P05AtanArgument = q11EdgeS000G030082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P05AtanMagnitude = q11EdgeS000G030082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P05AtanMagnitude = N3.frac (6123355050517390837) (214320871000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (214320871000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214320870999999999 rfl
  have hInt5 : (1 : Int) * 214320871000000000 < (6123355050517390837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5909034179517390836 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (214320871000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 214320871000000000 * (6123355050517390837 : Int) = (214320871000000000 : Int) * 1 * (6123355050517390837 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P05AtanMagnitude) = N3.frac (214320871000000000) (6123355050517390837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P05AtanReduced = N3.frac (214320871000000000) (6123355050517390837) := rfl
  have hInt14 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (214320871000000000 : Int) * 6123355050517390837 = (214320871000000000 : Int) * 6123355050517390837 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P05AtanMagnitude) = q11EdgeS000G030082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P05AtanIndex_exact : atIdx q11EdgeS000G030082P05AtanReduced = q11EdgeS000G030082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P05AtanReduced = N3.frac (214320871000000000) (6123355050517390837) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6123355050517390837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6123355050517390836 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (214320871000000000 : Int) * 8 < (1 : Int) * 6123355050517390837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4408788082517390836 rfl
  have hBridge13 : q11EdgeS000G030082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P05AtanIndex]
theorem q11EdgeS000G030082P05AtanRatio_exact : (q11EdgeS000G030082P05AtanReduced - (q11EdgeS000G030082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P05AtanReduced * ((q11EdgeS000G030082P05AtanIndex : Rat) / 4)) = q11EdgeS000G030082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P05AtanReduced = N3.frac (214320871000000000) (6123355050517390837) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((214320871000000000 : Int) * 1 - (0 : Int) * 6123355050517390837) * (6123355050517390837 : Int) = (214320871000000000 : Int) * 6123355050517390837 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P05AtanReduced - ((q11EdgeS000G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (214320871000000000) (6123355050517390837) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214320871000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6123355050517390837 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P05AtanReduced * ((q11EdgeS000G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P05AtanReduced * ((q11EdgeS000G030082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (214320871000000000 : Int) * 1 * (6123355050517390837 : Int) = (214320871000000000 : Int) * 6123355050517390837 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P05AtanReduced - ((q11EdgeS000G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P05AtanReduced * ((q11EdgeS000G030082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (214320871000000000) (6123355050517390837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P05AtanRatio = N3.frac (214320871000000000) (6123355050517390837) := rfl
  have hInt35 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6123355050517390837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (214320871000000000 : Int) * 6123355050517390837 = (214320871000000000 : Int) * 6123355050517390837 := rfl
  have hBridge38 : ((q11EdgeS000G030082P05AtanReduced - ((q11EdgeS000G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P05AtanReduced * ((q11EdgeS000G030082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P05AtanDown_exact : rdn q11EdgeS000G030082P05AtanRatio = q11EdgeS000G030082P05AtanDown := by
  have hBridge1 : q11EdgeS000G030082P05AtanRatio = N3.frac (214320871000000000) (6123355050517390837) := rfl
  have hInt2 : 0 < (6123355050517390837 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38483525419 : Int) * 6123355050517390837 ≤ (214320871000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3432073518752814297 rfl
  have hInt4 : (214320871000000000 : Int) * 1099511627776 < ((38483525419 : Int)+1) * 6123355050517390837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2691281531764576539 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P05AtanRatio) = N3.frac (38483525419) 1099511627776 := root129_rdn_cert (38483525419 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38483525419 : Int) * 1099511627776 = (38483525419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P05AtanRatio) = q11EdgeS000G030082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P05AtanUp_exact : rup q11EdgeS000G030082P05AtanRatio = q11EdgeS000G030082P05AtanUp := by
  have hBridge1 : q11EdgeS000G030082P05AtanRatio = N3.frac (214320871000000000) (6123355050517390837) := rfl
  have hInt2 : 0 < (6123355050517390837 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38483525420 : Int)-1) * 6123355050517390837 < (214320871000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3432073518752814296 rfl
  have hInt4 : (214320871000000000 : Int) * 1099511627776 ≤ (38483525420 : Int) * 6123355050517390837 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691281531764576540 rfl
  have hBridge5 : (rup q11EdgeS000G030082P05AtanRatio) = N3.frac (38483525420) 1099511627776 := root129_rup_cert (38483525420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P05AtanUp = N3.frac (9620881355) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38483525420 : Int) * 274877906944 = (9620881355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P05AtanRatio) = q11EdgeS000G030082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P05AtanH0 : Rat := ((8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G030082P05AtanH1 : Rat := ((2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G030082P05AtanH2 : Rat := ((1223354629388618857706634775591356273282811549999322623520651533642080242893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G030082P05AtanH3 : Rat := ((144550939701229588829791352406632975980804571647375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G030082P05AtanH4 : Rat := ((13284855180202847549637887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G030082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P05AtanP1 : Rat := ((1480981728674819125561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G030082P05AtanP2 : Rat := ((2193306880668655573776938351038912683564721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G030082P05AtanP3 : Rat := ((3248247415647040758388748374948721761462682019425264921568933481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G030082P05AtanP4 : Rat := ((4810595072788468141077713217681971319366362801927897119085298467972350107831795807841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G030082P05AtanP5 : Rat := ((7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G030082P05AtanP6 : Rat := ((10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G030082P05AtanH6_exact : hsum (-q11EdgeS000G030082P05AtanDown ^ 2) 6 0 = q11EdgeS000G030082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge8 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (-1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P05AtanH5_exact : hsum (-q11EdgeS000G030082P05AtanDown ^ 2) 5 1 = q11EdgeS000G030082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge8 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (-1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1480981728674819125561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH6)) = q11EdgeS000G030082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P05AtanDown ^ 2) 5 0 q11EdgeS000G030082P05AtanH6 q11EdgeS000G030082P05AtanH5 q11EdgeS000G030082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c97684b066377754 : q11EdgeS000G030082P05AtanH4 = N3.frac (13284855180202847549637887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanH4_exact : hsum (-q11EdgeS000G030082P05AtanDown ^ 2) 4 2 = q11EdgeS000G030082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge8 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (-1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P05AtanH4 = N3.frac (13284855180202847549637887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c97684b066377754
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1480981728674819125561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1480981728674819125561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH5) = N3.frac (-1480981728674819125561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1480981728674819125561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284855180202847549637887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH5)) = N3.frac (13284855180202847549637887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284855180202847549637887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284855180202847549637887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH5)) = q11EdgeS000G030082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P05AtanDown ^ 2) 4 1 q11EdgeS000G030082P05AtanH5 q11EdgeS000G030082P05AtanH4 q11EdgeS000G030082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c386253fe628f0b : q11EdgeS000G030082P05AtanH3 = N3.frac (144550939701229588829791352406632975980804571647375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanH3_exact : hsum (-q11EdgeS000G030082P05AtanDown ^ 2) 3 3 = q11EdgeS000G030082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge8 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (-1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P05AtanH3 = N3.frac (144550939701229588829791352406632975980804571647375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c386253fe628f0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P05AtanH4 = N3.frac (13284855180202847549637887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c97684b066377754
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1480981728674819125561 : Int) * (13284855180202847549637887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19674627789971438910492290325577566447535729607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH4) = N3.frac (-19674627789971438910492290325577566447535729607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19674627789971438910492290325577566447535729607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144550939701229588829791352406632975980804571647375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH4)) = N3.frac (144550939701229588829791352406632975980804571647375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144550939701229588829791352406632975980804571647375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144550939701229588829791352406632975980804571647375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH4)) = q11EdgeS000G030082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P05AtanDown ^ 2) 3 2 q11EdgeS000G030082P05AtanH4 q11EdgeS000G030082P05AtanH3 q11EdgeS000G030082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2c0f53a22656a2dd : q11EdgeS000G030082P05AtanH2 = N3.frac (1223354629388618857706634775591356273282811549999322623520651533642080242893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanH2_exact : hsum (-q11EdgeS000G030082P05AtanDown ^ 2) 2 4 = q11EdgeS000G030082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge8 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (-1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P05AtanH2 = N3.frac (1223354629388618857706634775591356273282811549999322623520651533642080242893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c0f53a22656a2dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P05AtanH3 = N3.frac (144550939701229588829791352406632975980804571647375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c386253fe628f0b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1480981728674819125561 : Int) * (144550939701229588829791352406632975980804571647375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-214077300560296538918078484697251637126958107096262891524312770741052375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH3) = N3.frac (-214077300560296538918078484697251637126958107096262891524312770741052375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-214077300560296538918078484697251637126958107096262891524312770741052375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223354629388618857706634775591356273282811549999322623520651533642080242893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH3)) = N3.frac (1223354629388618857706634775591356273282811549999322623520651533642080242893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223354629388618857706634775591356273282811549999322623520651533642080242893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223354629388618857706634775591356273282811549999322623520651533642080242893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH3)) = q11EdgeS000G030082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P05AtanDown ^ 2) 2 3 q11EdgeS000G030082P05AtanH3 q11EdgeS000G030082P05AtanH2 q11EdgeS000G030082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d93479d554b4853 : q11EdgeS000G030082P05AtanH1 = N3.frac (2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanH1_exact : hsum (-q11EdgeS000G030082P05AtanDown ^ 2) 1 5 = q11EdgeS000G030082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge8 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (-1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P05AtanH1 = N3.frac (2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d93479d554b4853
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P05AtanH2 = N3.frac (1223354629388618857706634775591356273282811549999322623520651533642080242893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c0f53a22656a2dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1480981728674819125561 : Int) * (1223354629388618857706634775591356273282811549999322623520651533642080242893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1811765853814299440674787096623285000602570989023073854833201874925628610791677022166048744887973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH2) = N3.frac (-1811765853814299440674787096623285000602570989023073854833201874925628610791677022166048744887973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1811765853814299440674787096623285000602570989023073854833201874925628610791677022166048744887973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH2)) = N3.frac (2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH2)) = q11EdgeS000G030082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P05AtanDown ^ 2) 1 4 q11EdgeS000G030082P05AtanH2 q11EdgeS000G030082P05AtanH1 q11EdgeS000G030082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_90be1a6118f8e70d : q11EdgeS000G030082P05AtanH0 = N3.frac (8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanH0_exact : hsum (-q11EdgeS000G030082P05AtanDown ^ 2) 0 6 = q11EdgeS000G030082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge8 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (-1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P05AtanH0 = N3.frac (8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90be1a6118f8e70d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P05AtanH1 = N3.frac (2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d93479d554b4853
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1480981728674819125561 : Int) * (2465253260634836845725575283529209407365521152332910875433999855159738154665848158254355161666857307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3650995035556215098408736521161614659998901182082601596288581847568337506952054223502487797154707989266241931104703324227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH1) = N3.frac (-3650995035556215098408736521161614659998901182082601596288581847568337506952054223502487797154707989266241931104703324227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3650995035556215098408736521161614659998901182082601596288581847568337506952054223502487797154707989266241931104703324227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH1)) = N3.frac (8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P05AtanDown ^ 2)) * q11EdgeS000G030082P05AtanH1)) = q11EdgeS000G030082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P05AtanDown ^ 2) 0 5 q11EdgeS000G030082P05AtanH1 q11EdgeS000G030082P05AtanH0 q11EdgeS000G030082P05AtanH1_exact hBridge33
theorem q11EdgeS000G030082P05AtanP0_exact : (q11EdgeS000G030082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a0369971274c6a1 : q11EdgeS000G030082P05AtanP1 = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanP1_exact : (q11EdgeS000G030082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P05AtanP1 = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a0369971274c6a1
  have hBridge2 : q11EdgeS000G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge10 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1480981728674819125561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P05AtanP0 * (q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1480981728674819125561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1480981728674819125561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P05AtanP0 * (q11EdgeS000G030082P05AtanDown ^ 2)) = q11EdgeS000G030082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05AtanDown ^ 2) 0 q11EdgeS000G030082P05AtanP0 q11EdgeS000G030082P05AtanP1 q11EdgeS000G030082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d401a78272e697e : q11EdgeS000G030082P05AtanP2 = N3.frac (2193306880668655573776938351038912683564721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanP2_exact : (q11EdgeS000G030082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P05AtanP2 = N3.frac (2193306880668655573776938351038912683564721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d401a78272e697e
  have hBridge2 : q11EdgeS000G030082P05AtanP1 = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a0369971274c6a1
  have hBridge3 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge10 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1480981728674819125561 : Int) * (1480981728674819125561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2193306880668655573776938351038912683564721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P05AtanP1 * (q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (2193306880668655573776938351038912683564721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2193306880668655573776938351038912683564721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2193306880668655573776938351038912683564721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P05AtanP1 * (q11EdgeS000G030082P05AtanDown ^ 2)) = q11EdgeS000G030082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05AtanDown ^ 2) 1 q11EdgeS000G030082P05AtanP1 q11EdgeS000G030082P05AtanP2 q11EdgeS000G030082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_caba0f590d5725c5 : q11EdgeS000G030082P05AtanP3 = N3.frac (3248247415647040758388748374948721761462682019425264921568933481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanP3_exact : (q11EdgeS000G030082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P05AtanP3 = N3.frac (3248247415647040758388748374948721761462682019425264921568933481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_caba0f590d5725c5
  have hBridge2 : q11EdgeS000G030082P05AtanP2 = N3.frac (2193306880668655573776938351038912683564721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d401a78272e697e
  have hBridge3 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge10 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2193306880668655573776938351038912683564721 : Int) * (1480981728674819125561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3248247415647040758388748374948721761462682019425264921568933481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P05AtanP2 * (q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (3248247415647040758388748374948721761462682019425264921568933481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3248247415647040758388748374948721761462682019425264921568933481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3248247415647040758388748374948721761462682019425264921568933481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P05AtanP2 * (q11EdgeS000G030082P05AtanDown ^ 2)) = q11EdgeS000G030082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05AtanDown ^ 2) 2 q11EdgeS000G030082P05AtanP2 q11EdgeS000G030082P05AtanP3 q11EdgeS000G030082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2f52aa94bb5f603 : q11EdgeS000G030082P05AtanP4 = N3.frac (4810595072788468141077713217681971319366362801927897119085298467972350107831795807841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanP4_exact : (q11EdgeS000G030082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P05AtanP4 = N3.frac (4810595072788468141077713217681971319366362801927897119085298467972350107831795807841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2f52aa94bb5f603
  have hBridge2 : q11EdgeS000G030082P05AtanP3 = N3.frac (3248247415647040758388748374948721761462682019425264921568933481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_caba0f590d5725c5
  have hBridge3 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge10 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3248247415647040758388748374948721761462682019425264921568933481 : Int) * (1480981728674819125561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4810595072788468141077713217681971319366362801927897119085298467972350107831795807841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P05AtanP3 * (q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (4810595072788468141077713217681971319366362801927897119085298467972350107831795807841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4810595072788468141077713217681971319366362801927897119085298467972350107831795807841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4810595072788468141077713217681971319366362801927897119085298467972350107831795807841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P05AtanP3 * (q11EdgeS000G030082P05AtanDown ^ 2)) = q11EdgeS000G030082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05AtanDown ^ 2) 3 q11EdgeS000G030082P05AtanP3 q11EdgeS000G030082P05AtanP4 q11EdgeS000G030082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_56a2a27a948fdbd7 : q11EdgeS000G030082P05AtanP5 = N3.frac (7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanP5_exact : (q11EdgeS000G030082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P05AtanP5 = N3.frac (7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56a2a27a948fdbd7
  have hBridge2 : q11EdgeS000G030082P05AtanP4 = N3.frac (4810595072788468141077713217681971319366362801927897119085298467972350107831795807841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2f52aa94bb5f603
  have hBridge3 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge10 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4810595072788468141077713217681971319366362801927897119085298467972350107831795807841 : Int) * (1480981728674819125561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P05AtanP4 * (q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P05AtanP4 * (q11EdgeS000G030082P05AtanDown ^ 2)) = q11EdgeS000G030082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05AtanDown ^ 2) 4 q11EdgeS000G030082P05AtanP4 q11EdgeS000G030082P05AtanP5 q11EdgeS000G030082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bdd0db3a447590ef : q11EdgeS000G030082P05AtanP6 = N3.frac (10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanP6_exact : (q11EdgeS000G030082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P05AtanP6 = N3.frac (10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bdd0db3a447590ef
  have hBridge2 : q11EdgeS000G030082P05AtanP5 = N3.frac (7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56a2a27a948fdbd7
  have hBridge3 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38483525419 : Int) * (38483525419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1480981728674819125561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P05AtanDown ^ 2) = (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanDown) := pow_two q11EdgeS000G030082P05AtanDown
  have hBridge10 : (q11EdgeS000G030082P05AtanDown ^ 2) = N3.frac (1480981728674819125561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7124403406852832886493388720297855656703315376603589217423228483366155915245513553332716633967569207323801 : Int) * (1480981728674819125561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P05AtanP5 * (q11EdgeS000G030082P05AtanDown ^ 2)) = N3.frac (10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P05AtanP5 * (q11EdgeS000G030082P05AtanDown ^ 2)) = q11EdgeS000G030082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P05AtanDown ^ 2) 5 q11EdgeS000G030082P05AtanP5 q11EdgeS000G030082P05AtanP6 q11EdgeS000G030082P05AtanP5_exact hBridge19
def q11EdgeS000G030082P05AtanSeries : QI := ⟨((5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Rat) / (45045 * 2 ^ 520)), ((5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G030082P05AtanShifted : QI := ⟨((5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Rat) / (45045 * 2 ^ 520)), ((5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G030082P05AtanPositive : QI := ⟨((4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G030082P05AtanValue : QI := ⟨((1688641003829 : Rat) / 1099511627776), ((1688641003831 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a064e73e1cc92529 : q11EdgeS000G030082P05AtanSeries.lo = N3.frac (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41f82af990b4d2e7 : q11EdgeS000G030082P05AtanSeries.hi = N3.frac (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanSeries_exact : atser q11EdgeS000G030082P05AtanRatio = q11EdgeS000G030082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P05AtanRatio q11EdgeS000G030082P05AtanDown q11EdgeS000G030082P05AtanUp q11EdgeS000G030082P05AtanH0 q11EdgeS000G030082P05AtanP6 q11EdgeS000G030082P05AtanSeries
    q11EdgeS000G030082P05AtanDown_exact q11EdgeS000G030082P05AtanUp_exact q11EdgeS000G030082P05AtanH0_exact q11EdgeS000G030082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P05AtanDown = N3.frac (38483525419) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P05AtanUp = N3.frac (9620881355) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G030082P05AtanH0 = N3.frac (8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90be1a6118f8e70d
  have hBridge7 : q11EdgeS000G030082P05AtanP6 = N3.frac (10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bdd0db3a447590ef
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38483525419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38483525419 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38483525419 : Int) * (8943844832535582048059351194469274529892431670971176870361946088565775672781402685168218661318522877936138248954465361223613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (344190679956474869968452121313006338585604669545539929506918820029628653356934936665145997143801527228588410562337317902203927828518847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanH0) = N3.frac (344190679956474869968452121313006338585604669545539929506918820029628653356934936665145997143801527228588410562337317902203927828518847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38483525419 : Int) * (10551111273257679167090444691041559088998110555491283020670860100470020194872379774970071924195991916848587423027125307802777361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (406043958883109351163671876539711440786849270805221000158910147109030916016814560531082262859054696069961148468308082709326381610841239259 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanP6) = N3.frac (406043958883109351163671876539711440786849270805221000158910147109030916016814560531082262859054696069961148468308082709326381610841239259) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (406043958883109351163671876539711440786849270805221000158910147109030916016814560531082262859054696069961148468308082709326381610841239259 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (406043958883109351163671876539711440786849270805221000158910147109030916016814560531082262859054696069961148468308082709326381610841239259 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanP6) / (13 : Rat)) = N3.frac (406043958883109351163671876539711440786849270805221000158910147109030916016814560531082262859054696069961148468308082709326381610841239259) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((344190679956474869968452121313006338585604669545539929506918820029628653356934936665145997143801527228588410562337317902203927828518847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (406043958883109351163671876539711440786849270805221000158910147109030916016814560531082262859054696069961148468308082709326381610841239259 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanH0) - ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanP6) / (13 : Rat))) = N3.frac (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((344190679956474869968452121313006338585604669545539929506918820029628653356934936665145997143801527228588410562337317902203927828518847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (406043958883109351163671876539711440786849270805221000158910147109030916016814560531082262859054696069961148468308082709326381610841239259 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5409312998311272702612499759060289468758470445143046140693535661972922587572281191127641703263569939686250629228460012078836407234494708971318796954133436920371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanH0) + ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanP6) / (13 : Rat))) = N3.frac (5409312998311272702612499759060289468758470445143046140693535661972922587572281191127641703263569939686250629228460012078836407234494708971318796954133436920371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9620881355 : Int) * 1099511627776 - (38483525419 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G030082P05AtanUp - q11EdgeS000G030082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5409312998311272702612499759060289468758470445143046140693535661972922587572281191127641703263569939686250629228460012078836407234494708971318796954133436920371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanH0) + ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P05AtanUp - q11EdgeS000G030082P05AtanDown)) = N3.frac (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P05AtanSeries.lo = N3.frac (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a064e73e1cc92529
  have hBridge52 : q11EdgeS000G030082P05AtanSeries.hi = N3.frac (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41f82af990b4d2e7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanH0) - ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanP6) / (13 : Rat))) = q11EdgeS000G030082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanH0) + ((q11EdgeS000G030082P05AtanDown * q11EdgeS000G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P05AtanUp - q11EdgeS000G030082P05AtanDown)) = q11EdgeS000G030082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3782b2813487f6d8 : q11EdgeS000G030082P05AtanShifted.lo = N3.frac (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d10f3520898b1ba5 : q11EdgeS000G030082P05AtanShifted.hi = N3.frac (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanShifted_exact : atanS q11EdgeS000G030082P05AtanReduced = q11EdgeS000G030082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P05AtanReduced q11EdgeS000G030082P05AtanRatio q11EdgeS000G030082P05AtanIndex q11EdgeS000G030082P05AtanSeries q11EdgeS000G030082P05AtanShifted
    q11EdgeS000G030082P05AtanIndex_exact q11EdgeS000G030082P05AtanRatio_exact q11EdgeS000G030082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P05AtanSeries.lo = N3.frac (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a064e73e1cc92529
  have hBridge5 : q11EdgeS000G030082P05AtanSeries.hi = N3.frac (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41f82af990b4d2e7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P05AtanSeries.lo) = N3.frac (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P05AtanSeries.hi) = N3.frac (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P05AtanShifted.lo = N3.frac (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3782b2813487f6d8
  have hBridge17 : q11EdgeS000G030082P05AtanShifted.hi = N3.frac (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d10f3520898b1ba5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P05AtanSeries.lo) = q11EdgeS000G030082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P05AtanSeries.hi) = q11EdgeS000G030082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_af32f904b289ad6c : q11EdgeS000G030082P05AtanPositive.lo = N3.frac (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd53841ec0ffb2e5 : q11EdgeS000G030082P05AtanPositive.hi = N3.frac (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P05AtanPositive_exact : atanP q11EdgeS000G030082P05AtanMagnitude = q11EdgeS000G030082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P05AtanMagnitude q11EdgeS000G030082P05AtanReduced q11EdgeS000G030082P05AtanShifted q11EdgeS000G030082P05AtanPositive
    q11EdgeS000G030082P05AtanReduced_exact q11EdgeS000G030082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P05AtanMagnitude = N3.frac (6123355050517390837) (214320871000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (214320871000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214320870999999999 rfl
  have hInt7 : (1 : Int) * 214320871000000000 < (6123355050517390837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5909034179517390836 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P05AtanShifted.lo = N3.frac (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3782b2813487f6d8
  have hBridge24 : q11EdgeS000G030082P05AtanShifted.hi = N3.frac (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d10f3520898b1ba5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5409312998451891866061483629122873515974503621385491744029879287463373312818606061102778045621889128098745625069354416191200168562820163035792337765755277898291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P05AtanShifted.hi) = N3.frac (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5409312998311272699798615124000341665194224340722845856040670215292741056471033871662057455267045035205850547615210968314005648349119695795686972391003648855501 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P05AtanShifted.lo) = N3.frac (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P05AtanPositive.lo = N3.frac (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af32f904b289ad6c
  have hBridge46 : q11EdgeS000G030082P05AtanPositive.hi = N3.frac (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd53841ec0ffb2e5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P05AtanShifted.hi) = q11EdgeS000G030082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P05AtanShifted.lo) = q11EdgeS000G030082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P05AtanValue_exact : atanI q11EdgeS000G030082P05AtanArgument = q11EdgeS000G030082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P05AtanArgument q11EdgeS000G030082P05AtanMagnitude q11EdgeS000G030082P05AtanPositive q11EdgeS000G030082P05AtanValue
    q11EdgeS000G030082P05AtanMagnitude_exact q11EdgeS000G030082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P05AtanArgument = N3.frac (6123355050517390837) (214320871000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (214320871000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214320870999999999 rfl
  have hInt7 : (0 : Int) * 214320871000000000 ≤ (6123355050517390837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6123355050517390837 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P05AtanPositive.lo = N3.frac (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af32f904b289ad6c
  have hBridge10 : q11EdgeS000G030082P05AtanPositive.hi = N3.frac (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd53841ec0ffb2e5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688641003829 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1755321463957521078979635799072396401830688727814750625379112923599433024938397169636804414282593529551462231412881001103065584041358457325807664586134534080112748749737951232 rfl
  have hInt13 : (4529100138171578377196729123882351055293233219177805833427572500653596663243201659007157094126351960499309363744848130169902895540928273271564485746321223426889370573626468057 : Int) * 1099511627776 < ((1688641003829 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1193676134696113131715246798799587674401284091465446443466384269918373912242574136857533611893813525625771582317637866869138242380829693275936005919134304319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P05AtanPositive.lo) = N3.frac (1688641003829) 1099511627776 := root129_rdn_cert (1688641003829 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688641003831 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1755321539181244730847894845572111431898211628040851933254260285761745991521304443888660068573088465549327910533359551241841278020378086345554535943628121785878453218101428223 rfl
  have hInt17 : (4529100138174260474956661270557918494130450141640253939843682794135576419346011683378080185482538114579939605615501883430507282844858052426643579016591947143513315671758280999 : Int) * 1099511627776 ≤ (1688641003831 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1193676059472389479846987752299872644333761191239345135591236907756060945659666862605677957603318589627905903197159316730362548401810064256189134561640716614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G030082P05AtanPositive.hi) = N3.frac (1688641003831) 1099511627776 := root129_rup_cert (1688641003831 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P05AtanValue.lo = N3.frac (1688641003829) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082P05AtanValue.hi = N3.frac (1688641003831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688641003829 : Int) * 1099511627776 = (1688641003829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P05AtanPositive.lo) = q11EdgeS000G030082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688641003831 : Int) * 1099511627776 = (1688641003831 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P05AtanPositive.hi) = q11EdgeS000G030082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P05 : EV := ⟨⟨((-218846593611 : Rat) / 274877906944), ((-875386374441 : Rat) / 1099511627776)⟩, ⟨((468260725431 : Rat) / 1099511627776), ((58532590679 : Rat) / 137438953472)⟩, ⟨((1688641003829 : Rat) / 1099511627776), ((1688641003831 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082P05AtU_exact : edge q11EdgeS000G030082P05U q11EdgeS000G030082Y = q11EdgeS000G030082P05 := by
  refine q11Edge082_exact q11EdgeS000G030082P05U q11EdgeS000G030082Y q11EdgeS000G030082P05LogArgument q11EdgeS000G030082P05AtanArgument q11EdgeS000G030082P05LogValue q11EdgeS000G030082P05AtanValue q11EdgeS000G030082P05
    q11EdgeS000G030082P05LogArgument_exact q11EdgeS000G030082P05AtanArgument_exact q11EdgeS000G030082P05LogValue_exact q11EdgeS000G030082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P05U = N3.frac (6123355050517390837) (4002189767345502500) := rfl
  have hBridge5 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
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
  have hInt17 : 0 < (4002189767345502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4002189767345502499 rfl
  have hInt18 : (0 : Int) * 4002189767345502500 ≤ (6123355050517390837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6123355050517390837 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P05LogValue.lo = N3.frac (468260725431) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G030082P05LogValue.hi = N3.frac (58532590679) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468260725431 : Int) * (1099511627776 : Int) = (468260725431 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.lo) = N3.frac (468260725431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (58532590679 : Int) * (137438953472 : Int) = (58532590679 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.hi) = N3.frac (58532590679) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P05AtanValue.lo = N3.frac (1688641003829) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082P05AtanValue.hi = N3.frac (1688641003831) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468260725431 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631250902345 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631250902345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (880090837152500836873535488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6123355050517390837 : Int) * (-631250902345 : Int) * (880090837152500836873535488000 : Int) = (-773074680203583204994256962553 : Int) * 4002189767345502500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.lo) - (1 : Rat))) = N3.frac (-773074680203583204994256962553) (880090837152500836873535488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1688641003829 : Int) * (13751419330507825576148992 : Int) = (1130971908584205047059375 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P05AtanValue.lo) = N3.frac (1130971908584205047059375) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (880090837152500836873535488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (880090837152500836873535488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-773074680203583204994256962553 : Int) * 13751419330507825576148992 + (1130971908584205047059375 : Int) * 880090837152500836873535488000) * (880090837152500836873535488000 : Int) = (-700692478054194081982456962553 : Int) * 880090837152500836873535488000 * 13751419330507825576148992 := rfl
  have hBridge57 : ((q11EdgeS000G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P05AtanValue.lo)) = N3.frac (-700692478054194081982456962553) (880090837152500836873535488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((58532590679 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-78906362793 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.hi) - (1 : Rat)) = N3.frac (-78906362793) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4002189767345502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550056773220313023045959680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6123355050517390837 : Int) * (-78906362793 : Int) * (550056773220313023045959680000 : Int) = (-483171675126474083740095927741 : Int) * 4002189767345502500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.hi) - (1 : Rat))) = N3.frac (-483171675126474083740095927741) (550056773220313023045959680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1688641003831 : Int) * (13751419330507825576148992 : Int) = (1130971908585544552503125 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P05AtanValue.hi) = N3.frac (1130971908585544552503125) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550056773220313023045959680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550056773220313023045959680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-483171675126474083740095927741 : Int) * 13751419330507825576148992 + (1130971908585544552503125 : Int) * 550056773220313023045959680000) * (550056773220313023045959680000 : Int) = (-437932798783052301639970927741 : Int) * 550056773220313023045959680000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P05AtanValue.hi)) = N3.frac (-437932798783052301639970927741) (550056773220313023045959680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (880090837152500836873535488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-875386374444 : Int) * 880090837152500836873535488000 ≤ (-700692478054194081982456962553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546432094042850999976561999872 rfl
  have hInt80 : (-700692478054194081982456962553 : Int) * 1099511627776 < ((-875386374444 : Int)+1) * 880090837152500836873535488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333658743109649836896973488127 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P05AtanValue.lo))) = N3.frac (-875386374444) 1099511627776 := root129_rdn_cert (-875386374444 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550056773220313023045959680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-875386374441 : Int)-1) * 550056773220313023045959680000 < (-437932798783052301639970927741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141906094651646745890714025983 rfl
  have hInt84 : (-437932798783052301639970927741 : Int) * 1099511627776 ≤ (-875386374441 : Int) * 550056773220313023045959680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408150678568666277155245654016 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P05AtanValue.hi))) = N3.frac (-875386374441) 1099511627776 := root129_rup_cert (-875386374441 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P05.g.lo = N3.frac (-218846593611) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-875386374444 : Int) * 274877906944 = (-218846593611 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P05AtanValue.lo))) = q11EdgeS000G030082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P05.g.hi = N3.frac (-875386374441) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-875386374441 : Int) * 1099511627776 = (-875386374441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P05AtanValue.hi))) = q11EdgeS000G030082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P05.l.lo = N3.frac (468260725431) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468260725431 : Int) * 1099511627776 = (468260725431 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.lo) = q11EdgeS000G030082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P05.l.hi = N3.frac (58532590679) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (58532590679 : Int) * 137438953472 = (58532590679 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P05LogValue.hi) = q11EdgeS000G030082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P05.a.lo = N3.frac (1688641003829) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688641003829 : Int) * 1099511627776 = (1688641003829 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082P05AtanValue.lo = q11EdgeS000G030082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P05.a.hi = N3.frac (1688641003831) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688641003831 : Int) * 1099511627776 = (1688641003831 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082P05AtanValue.hi = q11EdgeS000G030082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P05_exact : edge (q11EdgeS000G030082X - pinnedEdge 5) q11EdgeS000G030082Y = q11EdgeS000G030082P05 := by
  rw [q11EdgeS000G030082P05U_exact]
  exact q11EdgeS000G030082P05AtU_exact

end Li2Lean.P0.Q11Data
end
