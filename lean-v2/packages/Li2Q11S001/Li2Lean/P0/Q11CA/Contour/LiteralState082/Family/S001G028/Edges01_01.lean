/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G028.Coordinates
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
def q11EdgeS001G028082P01U : Rat := ((5074869006828678756103 : Rat) / 2506913543738235422500)
def q11EdgeS001G028082P01LogArgument : Rat := ((25844933723264501255072829568052415359746609 : Rat) / 6284615515778197606720145374033753506250000)
def q11EdgeS001G028082P01AtanArgument : Rat := ((5074869006828678756103 : Rat) / 301061931825000000000)
theorem q11EdgeS001G028082P01U_exact : q11EdgeS001G028082X - pinnedEdge 1 = q11EdgeS001G028082P01U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (12 : Int) * 5013827087476470845000) * (2506913543738235422500 : Int) = (5074869006828678756103 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 1) = N3.frac (5074869006828678756103) (2506913543738235422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P01U = N3.frac (5074869006828678756103) (2506913543738235422500) := rfl
  have hInt9 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5074869006828678756103 : Int) * 2506913543738235422500 = (5074869006828678756103 : Int) * 2506913543738235422500 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 1) = q11EdgeS001G028082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P01LogArgument_exact : q11EdgeS001G028082P01U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P01LogArgument := by
  have hBridge1 : q11EdgeS001G028082P01U = N3.frac (5074869006828678756103) (2506913543738235422500) := rfl
  have hInt2 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074869006828678756103 : Int) * (5074869006828678756103 : Int) * (6284615515778197606720145374033753506250000 : Int) = (25754295436470300307242204568052415359746609 : Int) * 2506913543738235422500 * 2506913543738235422500 := rfl
  have hBridge6 : (q11EdgeS001G028082P01U * q11EdgeS001G028082P01U) = N3.frac (25754295436470300307242204568052415359746609) (6284615515778197606720145374033753506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01U ^ 2) = (q11EdgeS001G028082P01U * q11EdgeS001G028082P01U) := pow_two q11EdgeS001G028082P01U
  have hBridge8 : (q11EdgeS001G028082P01U ^ 2) = N3.frac (25754295436470300307242204568052415359746609) (6284615515778197606720145374033753506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120424772730000000 : Int) * (120424772730000000 : Int) * (1005538482524511617075223259845400561 : Int) = (14502125887072151652900000000000000 : Int) * 1002765417495294169 * 1002765417495294169 := rfl
  have hBridge14 : (q11EdgeS001G028082Y * q11EdgeS001G028082Y) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G028082Y ^ 2) = (q11EdgeS001G028082Y * q11EdgeS001G028082Y) := pow_two q11EdgeS001G028082Y
  have hBridge16 : (q11EdgeS001G028082Y ^ 2) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := hBridge15.trans hBridge14
  have hInt17 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25754295436470300307242204568052415359746609 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 6284615515778197606720145374033753506250000) * (6284615515778197606720145374033753506250000 : Int) = (25844933723264501255072829568052415359746609 : Int) * 6284615515778197606720145374033753506250000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P01U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (25844933723264501255072829568052415359746609) (6284615515778197606720145374033753506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P01LogArgument = N3.frac (25844933723264501255072829568052415359746609) (6284615515778197606720145374033753506250000) := rfl
  have hInt23 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25844933723264501255072829568052415359746609 : Int) * 6284615515778197606720145374033753506250000 = (25844933723264501255072829568052415359746609 : Int) * 6284615515778197606720145374033753506250000 := rfl
  have hBridge26 : ((q11EdgeS001G028082P01U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P01AtanArgument_exact : q11EdgeS001G028082P01U / q11EdgeS001G028082Y = q11EdgeS001G028082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P01U = N3.frac (5074869006828678756103) (2506913543738235422500) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5074869006828678756103 : Int) * 1002765417495294169 * (301061931825000000000 : Int) = (5074869006828678756103 : Int) * 2506913543738235422500 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P01U / q11EdgeS001G028082Y) = N3.frac (5074869006828678756103) (301061931825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P01AtanArgument = N3.frac (5074869006828678756103) (301061931825000000000) := rfl
  have hInt10 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074869006828678756103 : Int) * 301061931825000000000 = (5074869006828678756103 : Int) * 301061931825000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P01U / q11EdgeS001G028082Y) = q11EdgeS001G028082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P01LogK : Int := 2
def q11EdgeS001G028082P01LogDown : Rat := ((141301430237 : Rat) / 137438953472)
def q11EdgeS001G028082P01LogUp : Rat := ((1130411441897 : Rat) / 1099511627776)
def q11EdgeS001G028082P01LogY : Rat := ((3862476765 : Rat) / 278740383709)
theorem q11EdgeS001G028082P01LogK_exact : logRed q11EdgeS001G028082P01LogArgument = q11EdgeS001G028082P01LogK := by
  have hBridge1 : q11EdgeS001G028082P01LogArgument = N3.frac (25844933723264501255072829568052415359746609) (6284615515778197606720145374033753506250000) := rfl
  have hInt2 : (6284615515778197606720145374033753506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-829034499222369657688931584712959971529711 : Int) * 25844933723264501255072829568052415359746609 + (3409332143375963611837658658793450123438892 : Int) * 6284615515778197606720145374033753506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P01LogArgument.num = (25844933723264501255072829568052415359746609 : Int) ∧ q11EdgeS001G028082P01LogArgument.den = (6284615515778197606720145374033753506250000 : Nat) := N3.canonical hInt2 (-829034499222369657688931584712959971529711) (3409332143375963611837658658793450123438892) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25844933723264501255072829568052415359746609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25844933723264501255072829568052415359746609 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25844933723264501255072829568052415359746609 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6284615515778197606720145374033753506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6284615515778197606720145374033753506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6284615515778197606720145374033753506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25844933723264501255072829568052415359746609 : Int) * 1 * (25138462063112790426880581496135014025000000 : Int) = (25844933723264501255072829568052415359746609 : Int) * 6284615515778197606720145374033753506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P01LogArgument / pow2z (2 : Int)) = N3.frac (25844933723264501255072829568052415359746609) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25844933723264501255072829568052415359746609 : Int) * 3 ≤ (4 : Int) * 25138462063112790426880581496135014025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23019047082657657942303837280382810020760173 rfl
  have hBridge42 : (q11EdgeS001G028082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt45 : (2 : Int) * 25138462063112790426880581496135014025000000 ≤ (25844933723264501255072829568052415359746609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27257877043567922911457325711887218029239827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G028082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25844933723264501255072829568052415359746609 : Int) - (Nat.log2 6284615515778197606720145374033753506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G028082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G028082P01LogDown_exact : rdn (q11EdgeS001G028082P01LogArgument / pow2z q11EdgeS001G028082P01LogK) = q11EdgeS001G028082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogArgument = N3.frac (25844933723264501255072829568052415359746609) (6284615515778197606720145374033753506250000) := rfl
  have hInt10 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25844933723264501255072829568052415359746609 : Int) * 1 * (25138462063112790426880581496135014025000000 : Int) = (25844933723264501255072829568052415359746609 : Int) * 6284615515778197606720145374033753506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P01LogArgument / pow2z q11EdgeS001G028082P01LogK) = N3.frac (25844933723264501255072829568052415359746609) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25138462063112790426880581496135014025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130411441896 : Int) * 25138462063112790426880581496135014025000000 ≤ (25844933723264501255072829568052415359746609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18163715031778329350616023191026097086211584 rfl
  have hInt18 : (25844933723264501255072829568052415359746609 : Int) * 1099511627776 < ((1130411441896 : Int)+1) * 25138462063112790426880581496135014025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6974747031334461076264558305108916938788415 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P01LogArgument / pow2z q11EdgeS001G028082P01LogK)) = N3.frac (1130411441896) 1099511627776 := root129_rdn_cert (1130411441896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P01LogDown = N3.frac (141301430237) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130411441896 : Int) * 137438953472 = (141301430237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P01LogArgument / pow2z q11EdgeS001G028082P01LogK)) = q11EdgeS001G028082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P01LogUp_exact : rup (q11EdgeS001G028082P01LogArgument / pow2z q11EdgeS001G028082P01LogK) = q11EdgeS001G028082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogArgument = N3.frac (25844933723264501255072829568052415359746609) (6284615515778197606720145374033753506250000) := rfl
  have hInt10 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25844933723264501255072829568052415359746609 : Int) * 1 * (25138462063112790426880581496135014025000000 : Int) = (25844933723264501255072829568052415359746609 : Int) * 6284615515778197606720145374033753506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P01LogArgument / pow2z q11EdgeS001G028082P01LogK) = N3.frac (25844933723264501255072829568052415359746609) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25138462063112790426880581496135014025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130411441897 : Int)-1) * 25138462063112790426880581496135014025000000 < (25844933723264501255072829568052415359746609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18163715031778329350616023191026097086211583 rfl
  have hInt18 : (25844933723264501255072829568052415359746609 : Int) * 1099511627776 ≤ (1130411441897 : Int) * 25138462063112790426880581496135014025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6974747031334461076264558305108916938788416 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P01LogArgument / pow2z q11EdgeS001G028082P01LogK)) = N3.frac (1130411441897) 1099511627776 := root129_rup_cert (1130411441897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P01LogUp = N3.frac (1130411441897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130411441897 : Int) * 1099511627776 = (1130411441897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P01LogArgument / pow2z q11EdgeS001G028082P01LogK)) = q11EdgeS001G028082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P01LogY_exact : logCoordinate q11EdgeS001G028082P01LogDown = q11EdgeS001G028082P01LogY := by
  have hBridge1 : q11EdgeS001G028082P01LogDown = N3.frac (141301430237) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141301430237 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3862476765 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P01LogDown - (1 : Rat)) = N3.frac (3862476765) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141301430237 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278740383709 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P01LogDown + (1 : Rat)) = N3.frac (278740383709) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3862476765 : Int) * 137438953472 * (278740383709 : Int) = (3862476765 : Int) * 137438953472 * (278740383709 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P01LogDown - (1 : Rat)) / (q11EdgeS001G028082P01LogDown + (1 : Rat))) = N3.frac (3862476765) (278740383709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P01LogDown = ((q11EdgeS001G028082P01LogDown - (1 : Rat)) / (q11EdgeS001G028082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P01LogDown = N3.frac (3862476765) (278740383709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt23 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3862476765 : Int) * 278740383709 = (3862476765 : Int) * 278740383709 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P01LogDown = q11EdgeS001G028082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P01LogH0 : Rat := ((31147229278027902614794751190398895827314382151458029728338318071463451873344454733302162347498832816609537081363236 : Rat) / 31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411)
def q11EdgeS001G028082P01LogH1 : Rat := ((400905368396753588960821957337349663977625995767146152490567732546418734983067241901104054091 : Rat) / 1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993)
def q11EdgeS001G028082P01LogH2 : Rat := ((5160022743704076871911363996201460618013744227978411623607218708303776 : Rat) / 25796575123578314036529716491563727890663886327103965756077061346908255)
def q11EdgeS001G028082P01LogH3 : Rat := ((66413615565725472936785002945995463963201533671 : Rat) / 464825879142232787113628488558486027832620613597)
def q11EdgeS001G028082P01LogH4 : Rat := ((854792485153487562350516 : Rat) / 7691923949513814707071419)
def q11EdgeS001G028082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P01LogP1 : Rat := ((14918726760164865225 : Rat) / 77696201510240552596681)
def q11EdgeS001G028082P01LogP2 : Rat := ((222568408144459256088029022542414300625 : Rat) / 6036699729119906326151019331928389971852215761)
def q11EdgeS001G028082P01LogP3 : Rat := ((3320437266552040040216799602018444986348857430715758265625 : Rat) / 469028638610514800664176663482976870739343387765526650110492024489241)
def q11EdgeS001G028082P01LogP4 : Rat := ((49536696303958597317622331479629276946597215433868555099878751022507875390625 : Rat) / 36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121)
def q11EdgeS001G028082P01LogP5 : Rat := ((739024436760027098316385298756189891007064632495127886197973807591832010660907381565547353515625 : Rat) / 2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401)
def q11EdgeS001G028082P01LogP6 : Rat := ((11025303641107583400024748441594592826074709948378235152669798071461158721204218331843274891106699582310508056640625 : Rat) / 219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081)
theorem q11EdgeS001G028082P01LogH6_exact : hsum (q11EdgeS001G028082P01LogY ^ 2) 6 0 = q11EdgeS001G028082P01LogH6 := by
  have hBridge1 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt2 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge6 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge8 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P01LogH5_exact : hsum (q11EdgeS001G028082P01LogY ^ 2) 5 1 = q11EdgeS001G028082P01LogH5 := by
  have hBridge1 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt2 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge6 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge8 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14918726760164865225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77696201510240552596681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH6)) = q11EdgeS001G028082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 5 0 q11EdgeS001G028082P01LogH6 q11EdgeS001G028082P01LogH5 q11EdgeS001G028082P01LogH6_exact hBridge32
theorem q11EdgeS001G028082P01LogH4_exact : hsum (q11EdgeS001G028082P01LogY ^ 2) 4 2 = q11EdgeS001G028082P01LogH4 := by
  have hBridge1 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt2 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge6 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge8 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogH4 = N3.frac (854792485153487562350516) (7691923949513814707071419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (854658216612646078563491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14918726760164865225 : Int) * (1 : Int) * (854658216612646078563491 : Int) = (14918726760164865225 : Int) * 77696201510240552596681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH5) = N3.frac (14918726760164865225) (854658216612646078563491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (854658216612646078563491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7691923949513814707071419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 854658216612646078563491 + (14918726760164865225 : Int) * 9) * (7691923949513814707071419 : Int) = (854792485153487562350516 : Int) * 9 * 854658216612646078563491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH5)) = N3.frac (854792485153487562350516) (7691923949513814707071419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7691923949513814707071419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7691923949513814707071419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (854792485153487562350516 : Int) * 7691923949513814707071419 = (854792485153487562350516 : Int) * 7691923949513814707071419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH5)) = q11EdgeS001G028082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 4 1 q11EdgeS001G028082P01LogH5 q11EdgeS001G028082P01LogH4 q11EdgeS001G028082P01LogH5_exact hBridge32
theorem q11EdgeS001G028082P01LogH3_exact : hsum (q11EdgeS001G028082P01LogY ^ 2) 3 3 = q11EdgeS001G028082P01LogH3 := by
  have hBridge1 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt2 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge6 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge8 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogH3 = N3.frac (66413615565725472936785002945995463963201533671) (464825879142232787113628488558486027832620613597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P01LogH4 = N3.frac (854792485153487562350516) (7691923949513814707071419) := rfl
  have hInt19 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7691923949513814707071419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66403697020318969587661212651212289690374373371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14918726760164865225 : Int) * (854792485153487562350516 : Int) * (66403697020318969587661212651212289690374373371 : Int) = (1416935058071907017684327826167753261022900 : Int) * 77696201510240552596681 * 7691923949513814707071419 := rfl
  have hBridge23 : ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH4) = N3.frac (1416935058071907017684327826167753261022900) (66403697020318969587661212651212289690374373371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66403697020318969587661212651212289690374373371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (464825879142232787113628488558486027832620613597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66403697020318969587661212651212289690374373371 + (1416935058071907017684327826167753261022900 : Int) * 7) * (464825879142232787113628488558486027832620613597 : Int) = (66413615565725472936785002945995463963201533671 : Int) * 7 * 66403697020318969587661212651212289690374373371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH4)) = N3.frac (66413615565725472936785002945995463963201533671) (464825879142232787113628488558486027832620613597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (464825879142232787113628488558486027832620613597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (464825879142232787113628488558486027832620613597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66413615565725472936785002945995463963201533671 : Int) * 464825879142232787113628488558486027832620613597 = (66413615565725472936785002945995463963201533671 : Int) * 464825879142232787113628488558486027832620613597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH4)) = q11EdgeS001G028082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 3 2 q11EdgeS001G028082P01LogH4 q11EdgeS001G028082P01LogH3 q11EdgeS001G028082P01LogH4_exact hBridge32
theorem q11EdgeS001G028082P01LogH2_exact : hsum (q11EdgeS001G028082P01LogY ^ 2) 2 4 = q11EdgeS001G028082P01LogH2 := by
  have hBridge1 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt2 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge6 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge8 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogH2 = N3.frac (5160022743704076871911363996201460618013744227978411623607218708303776) (25796575123578314036529716491563727890663886327103965756077061346908255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P01LogH3 = N3.frac (66413615565725472936785002945995463963201533671) (464825879142232787113628488558486027832620613597) := rfl
  have hInt19 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (464825879142232787113628488558486027832620613597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159315024715662807305943298312745578132777265420793151215412269381651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14918726760164865225 : Int) * (66413615565725472936785002945995463963201533671 : Int) * (5159315024715662807305943298312745578132777265420793151215412269381651 : Int) = (141543797682812921084139577743007976193392511523694478361287784425 : Int) * 77696201510240552596681 * 464825879142232787113628488558486027832620613597 := rfl
  have hBridge23 : ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH3) = N3.frac (141543797682812921084139577743007976193392511523694478361287784425) (5159315024715662807305943298312745578132777265420793151215412269381651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5159315024715662807305943298312745578132777265420793151215412269381651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25796575123578314036529716491563727890663886327103965756077061346908255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5159315024715662807305943298312745578132777265420793151215412269381651 + (141543797682812921084139577743007976193392511523694478361287784425 : Int) * 5) * (25796575123578314036529716491563727890663886327103965756077061346908255 : Int) = (5160022743704076871911363996201460618013744227978411623607218708303776 : Int) * 5 * 5159315024715662807305943298312745578132777265420793151215412269381651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH3)) = N3.frac (5160022743704076871911363996201460618013744227978411623607218708303776) (25796575123578314036529716491563727890663886327103965756077061346908255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25796575123578314036529716491563727890663886327103965756077061346908255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25796575123578314036529716491563727890663886327103965756077061346908255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5160022743704076871911363996201460618013744227978411623607218708303776 : Int) * 25796575123578314036529716491563727890663886327103965756077061346908255 = (5160022743704076871911363996201460618013744227978411623607218708303776 : Int) * 25796575123578314036529716491563727890663886327103965756077061346908255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH3)) = q11EdgeS001G028082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 2 3 q11EdgeS001G028082P01LogH3 q11EdgeS001G028082P01LogH2 q11EdgeS001G028082P01LogH3_exact hBridge32
theorem q11EdgeS001G028082P01LogH1_exact : hsum (q11EdgeS001G028082P01LogY ^ 2) 1 5 = q11EdgeS001G028082P01LogH1 := by
  have hBridge1 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt2 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge6 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge8 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogH1 = N3.frac (400905368396753588960821957337349663977625995767146152490567732546418734983067241901104054091) (1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P01LogH2 = N3.frac (5160022743704076871911363996201460618013744227978411623607218708303776) (25796575123578314036529716491563727890663886327103965756077061346908255) := rfl
  have hInt19 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25796575123578314036529716491563727890663886327103965756077061346908255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (400859179815119854555945521108330582238378992704939039763455747242258607305080713218264900331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14918726760164865225 : Int) * (5160022743704076871911363996201460618013744227978411623607218708303776 : Int) * (400859179815119854555945521108330582238378992704939039763455747242258607305080713218264900331 : Int) = (15396193877911468292145409673027246415667687402370909037328434720042559328842894279717920 : Int) * 77696201510240552596681 * 25796575123578314036529716491563727890663886327103965756077061346908255 := rfl
  have hBridge23 : ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH2) = N3.frac (15396193877911468292145409673027246415667687402370909037328434720042559328842894279717920) (400859179815119854555945521108330582238378992704939039763455747242258607305080713218264900331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (400859179815119854555945521108330582238378992704939039763455747242258607305080713218264900331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 400859179815119854555945521108330582238378992704939039763455747242258607305080713218264900331 + (15396193877911468292145409673027246415667687402370909037328434720042559328842894279717920 : Int) * 3) * (1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993 : Int) = (400905368396753588960821957337349663977625995767146152490567732546418734983067241901104054091 : Int) * 3 * 400859179815119854555945521108330582238378992704939039763455747242258607305080713218264900331 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH2)) = N3.frac (400905368396753588960821957337349663977625995767146152490567732546418734983067241901104054091) (1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (400905368396753588960821957337349663977625995767146152490567732546418734983067241901104054091 : Int) * 1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993 = (400905368396753588960821957337349663977625995767146152490567732546418734983067241901104054091 : Int) * 1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH2)) = q11EdgeS001G028082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 1 4 q11EdgeS001G028082P01LogH2 q11EdgeS001G028082P01LogH1 q11EdgeS001G028082P01LogH2_exact hBridge32
theorem q11EdgeS001G028082P01LogH0_exact : hsum (q11EdgeS001G028082P01LogY ^ 2) 0 6 = q11EdgeS001G028082P01LogH0 := by
  have hBridge1 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt2 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge6 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge8 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P01LogH0 = N3.frac (31147229278027902614794751190398895827314382151458029728338318071463451873344454733302162347498832816609537081363236) (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P01LogH1 = N3.frac (400905368396753588960821957337349663977625995767146152490567732546418734983067241901104054091) (1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993) := rfl
  have hInt19 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14918726760164865225 : Int) * (400905368396753588960821957337349663977625995767146152490567732546418734983067241901104054091 : Int) * (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 : Int) = (1993665882598133806173431265412626735880459845859438579583357692390340627787079518772197692446014707595374961825 : Int) * 77696201510240552596681 * 1202577539445359563667836563324991746715136978114817119290367241726775821915242139654794700993 := rfl
  have hBridge23 : ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH1) = N3.frac (1993665882598133806173431265412626735880459845859438579583357692390340627787079518772197692446014707595374961825) (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 + (1993665882598133806173431265412626735880459845859438579583357692390340627787079518772197692446014707595374961825 : Int) * 1) * (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 : Int) = (31147229278027902614794751190398895827314382151458029728338318071463451873344454733302162347498832816609537081363236 : Int) * 1 * 31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH1)) = N3.frac (31147229278027902614794751190398895827314382151458029728338318071463451873344454733302162347498832816609537081363236) (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31147229278027902614794751190398895827314382151458029728338318071463451873344454733302162347498832816609537081363236 : Int) * 31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 = (31147229278027902614794751190398895827314382151458029728338318071463451873344454733302162347498832816609537081363236 : Int) * 31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P01LogY ^ 2) * q11EdgeS001G028082P01LogH1)) = q11EdgeS001G028082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 0 5 q11EdgeS001G028082P01LogH1 q11EdgeS001G028082P01LogH0 q11EdgeS001G028082P01LogH1_exact hBridge32
theorem q11EdgeS001G028082P01LogP0_exact : (q11EdgeS001G028082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P01LogP0 := by
  have hBridge1 : q11EdgeS001G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P01LogP1_exact : (q11EdgeS001G028082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P01LogP1 := by
  have hBridge1 : q11EdgeS001G028082P01LogP1 = N3.frac (14918726760164865225) (77696201510240552596681) := rfl
  have hBridge2 : q11EdgeS001G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt4 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge8 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge10 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14918726760164865225 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 1 * 77696201510240552596681 := rfl
  have hBridge15 : (q11EdgeS001G028082P01LogP0 * (q11EdgeS001G028082P01LogY ^ 2)) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14918726760164865225 : Int) * 77696201510240552596681 = (14918726760164865225 : Int) * 77696201510240552596681 := rfl
  have hBridge19 : (q11EdgeS001G028082P01LogP0 * (q11EdgeS001G028082P01LogY ^ 2)) = q11EdgeS001G028082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 0 q11EdgeS001G028082P01LogP0 q11EdgeS001G028082P01LogP1 q11EdgeS001G028082P01LogP0_exact hBridge19
theorem q11EdgeS001G028082P01LogP2_exact : (q11EdgeS001G028082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P01LogP2 := by
  have hBridge1 : q11EdgeS001G028082P01LogP2 = N3.frac (222568408144459256088029022542414300625) (6036699729119906326151019331928389971852215761) := rfl
  have hBridge2 : q11EdgeS001G028082P01LogP1 = N3.frac (14918726760164865225) (77696201510240552596681) := rfl
  have hBridge3 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt4 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge8 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge10 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge9.trans hBridge8
  have hInt11 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6036699729119906326151019331928389971852215761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14918726760164865225 : Int) * (14918726760164865225 : Int) * (6036699729119906326151019331928389971852215761 : Int) = (222568408144459256088029022542414300625 : Int) * 77696201510240552596681 * 77696201510240552596681 := rfl
  have hBridge15 : (q11EdgeS001G028082P01LogP1 * (q11EdgeS001G028082P01LogY ^ 2)) = N3.frac (222568408144459256088029022542414300625) (6036699729119906326151019331928389971852215761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6036699729119906326151019331928389971852215761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6036699729119906326151019331928389971852215761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222568408144459256088029022542414300625 : Int) * 6036699729119906326151019331928389971852215761 = (222568408144459256088029022542414300625 : Int) * 6036699729119906326151019331928389971852215761 := rfl
  have hBridge19 : (q11EdgeS001G028082P01LogP1 * (q11EdgeS001G028082P01LogY ^ 2)) = q11EdgeS001G028082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 1 q11EdgeS001G028082P01LogP1 q11EdgeS001G028082P01LogP2 q11EdgeS001G028082P01LogP1_exact hBridge19
theorem q11EdgeS001G028082P01LogP3_exact : (q11EdgeS001G028082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P01LogP3 := by
  have hBridge1 : q11EdgeS001G028082P01LogP3 = N3.frac (3320437266552040040216799602018444986348857430715758265625) (469028638610514800664176663482976870739343387765526650110492024489241) := rfl
  have hBridge2 : q11EdgeS001G028082P01LogP2 = N3.frac (222568408144459256088029022542414300625) (6036699729119906326151019331928389971852215761) := rfl
  have hBridge3 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt4 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge8 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge10 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge9.trans hBridge8
  have hInt11 : (6036699729119906326151019331928389971852215761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469028638610514800664176663482976870739343387765526650110492024489241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222568408144459256088029022542414300625 : Int) * (14918726760164865225 : Int) * (469028638610514800664176663482976870739343387765526650110492024489241 : Int) = (3320437266552040040216799602018444986348857430715758265625 : Int) * 6036699729119906326151019331928389971852215761 * 77696201510240552596681 := rfl
  have hBridge15 : (q11EdgeS001G028082P01LogP2 * (q11EdgeS001G028082P01LogY ^ 2)) = N3.frac (3320437266552040040216799602018444986348857430715758265625) (469028638610514800664176663482976870739343387765526650110492024489241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469028638610514800664176663482976870739343387765526650110492024489241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469028638610514800664176663482976870739343387765526650110492024489241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3320437266552040040216799602018444986348857430715758265625 : Int) * 469028638610514800664176663482976870739343387765526650110492024489241 = (3320437266552040040216799602018444986348857430715758265625 : Int) * 469028638610514800664176663482976870739343387765526650110492024489241 := rfl
  have hBridge19 : (q11EdgeS001G028082P01LogP2 * (q11EdgeS001G028082P01LogY ^ 2)) = q11EdgeS001G028082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 2 q11EdgeS001G028082P01LogP2 q11EdgeS001G028082P01LogP3 q11EdgeS001G028082P01LogP2_exact hBridge19
theorem q11EdgeS001G028082P01LogP4_exact : (q11EdgeS001G028082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P01LogP4 := by
  have hBridge1 : q11EdgeS001G028082P01LogP4 = N3.frac (49536696303958597317622331479629276946597215433868555099878751022507875390625) (36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121) := rfl
  have hBridge2 : q11EdgeS001G028082P01LogP3 = N3.frac (3320437266552040040216799602018444986348857430715758265625) (469028638610514800664176663482976870739343387765526650110492024489241) := rfl
  have hBridge3 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt4 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge8 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge10 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge9.trans hBridge8
  have hInt11 : (469028638610514800664176663482976870739343387765526650110492024489241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3320437266552040040216799602018444986348857430715758265625 : Int) * (14918726760164865225 : Int) * (36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121 : Int) = (49536696303958597317622331479629276946597215433868555099878751022507875390625 : Int) * 469028638610514800664176663482976870739343387765526650110492024489241 * 77696201510240552596681 := rfl
  have hBridge15 : (q11EdgeS001G028082P01LogP3 * (q11EdgeS001G028082P01LogY ^ 2)) = N3.frac (49536696303958597317622331479629276946597215433868555099878751022507875390625) (36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49536696303958597317622331479629276946597215433868555099878751022507875390625 : Int) * 36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121 = (49536696303958597317622331479629276946597215433868555099878751022507875390625 : Int) * 36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121 := rfl
  have hBridge19 : (q11EdgeS001G028082P01LogP3 * (q11EdgeS001G028082P01LogY ^ 2)) = q11EdgeS001G028082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 3 q11EdgeS001G028082P01LogP3 q11EdgeS001G028082P01LogP4 q11EdgeS001G028082P01LogP3_exact hBridge19
theorem q11EdgeS001G028082P01LogP5_exact : (q11EdgeS001G028082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P01LogP5 := by
  have hBridge1 : q11EdgeS001G028082P01LogP5 = N3.frac (739024436760027098316385298756189891007064632495127886197973807591832010660907381565547353515625) (2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401) := rfl
  have hBridge2 : q11EdgeS001G028082P01LogP4 = N3.frac (49536696303958597317622331479629276946597215433868555099878751022507875390625) (36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121) := rfl
  have hBridge3 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt4 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge8 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge10 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge9.trans hBridge8
  have hInt11 : (36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49536696303958597317622331479629276946597215433868555099878751022507875390625 : Int) * (14918726760164865225 : Int) * (2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401 : Int) = (739024436760027098316385298756189891007064632495127886197973807591832010660907381565547353515625 : Int) * 36441743619556350414176865555302780203488999336812639978495977022023509755007337565296809121 * 77696201510240552596681 := rfl
  have hBridge15 : (q11EdgeS001G028082P01LogP4 * (q11EdgeS001G028082P01LogY ^ 2)) = N3.frac (739024436760027098316385298756189891007064632495127886197973807591832010660907381565547353515625) (2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (739024436760027098316385298756189891007064632495127886197973807591832010660907381565547353515625 : Int) * 2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401 = (739024436760027098316385298756189891007064632495127886197973807591832010660907381565547353515625 : Int) * 2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401 := rfl
  have hBridge19 : (q11EdgeS001G028082P01LogP4 * (q11EdgeS001G028082P01LogY ^ 2)) = q11EdgeS001G028082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 4 q11EdgeS001G028082P01LogP4 q11EdgeS001G028082P01LogP5 q11EdgeS001G028082P01LogP4_exact hBridge19
theorem q11EdgeS001G028082P01LogP6_exact : (q11EdgeS001G028082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P01LogP6 := by
  have hBridge1 : q11EdgeS001G028082P01LogP6 = N3.frac (11025303641107583400024748441594592826074709948378235152669798071461158721204218331843274891106699582310508056640625) (219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081) := rfl
  have hBridge2 : q11EdgeS001G028082P01LogP5 = N3.frac (739024436760027098316385298756189891007064632495127886197973807591832010660907381565547353515625) (2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401) := rfl
  have hBridge3 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hInt4 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge8 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge10 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge9.trans hBridge8
  have hInt11 : (2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (739024436760027098316385298756189891007064632495127886197973807591832010660907381565547353515625 : Int) * (14918726760164865225 : Int) * (219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081 : Int) = (11025303641107583400024748441594592826074709948378235152669798071461158721204218331843274891106699582310508056640625 : Int) * 2831385055649573134635325250830316654598045608328379117250794064888278321156060695798490013618762436536540155127401 * 77696201510240552596681 := rfl
  have hBridge15 : (q11EdgeS001G028082P01LogP5 * (q11EdgeS001G028082P01LogY ^ 2)) = N3.frac (11025303641107583400024748441594592826074709948378235152669798071461158721204218331843274891106699582310508056640625) (219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11025303641107583400024748441594592826074709948378235152669798071461158721204218331843274891106699582310508056640625 : Int) * 219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081 = (11025303641107583400024748441594592826074709948378235152669798071461158721204218331843274891106699582310508056640625 : Int) * 219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081 := rfl
  have hBridge19 : (q11EdgeS001G028082P01LogP5 * (q11EdgeS001G028082P01LogY ^ 2)) = q11EdgeS001G028082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01LogY ^ 2) 5 q11EdgeS001G028082P01LogP5 q11EdgeS001G028082P01LogP6 q11EdgeS001G028082P01LogP5_exact hBridge19
def q11EdgeS001G028082P01LogPositive : QI := ⟨((388680089675 : Rat) / 274877906944), ((777360179351 : Rat) / 549755813888)⟩
theorem q11EdgeS001G028082P01LogPositive_exact : logPos q11EdgeS001G028082P01LogArgument q11EdgeS001G028082P01LogK = q11EdgeS001G028082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P01LogArgument q11EdgeS001G028082P01LogK q11EdgeS001G028082P01LogDown q11EdgeS001G028082P01LogUp q11EdgeS001G028082P01LogY q11EdgeS001G028082P01LogH0 q11EdgeS001G028082P01LogP6 q11EdgeS001G028082P01LogPositive
    q11EdgeS001G028082P01LogDown_exact q11EdgeS001G028082P01LogUp_exact q11EdgeS001G028082P01LogY_exact q11EdgeS001G028082P01LogH0_exact q11EdgeS001G028082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P01LogDown = N3.frac (141301430237) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G028082P01LogUp = N3.frac (1130411441897) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082P01LogY = N3.frac (3862476765) (278740383709) := rfl
  have hBridge7 : q11EdgeS001G028082P01LogH0 = N3.frac (31147229278027902614794751190398895827314382151458029728338318071463451873344454733302162347498832816609537081363236) (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411) := rfl
  have hBridge8 : q11EdgeS001G028082P01LogP6 = N3.frac (11025303641107583400024748441594592826074709948378235152669798071461158721204218331843274891106699582310508056640625) (219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141301430237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141301430236 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278740383709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278740383708 rfl
  have hInt15 : (0 : Int) * 278740383709 ≤ (3862476765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3862476765 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G028082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3862476765 : Int) * (31147229278027902614794751190398895827314382151458029728338318071463451873344454733302162347498832816609537081363236 : Int) * (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 : Int) = (120305449380510498871327471716871826214657253410337350698386015610207192407488679248973873791472097618773843054171413575211540 : Int) * 278740383709 * 31145235612145304480988577759133483200578501691612170289758734713771061532716667653783390149806386801901941706401411 := rfl
  have hBridge21 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0) = N3.frac (120305449380510498871327471716871826214657253410337350698386015610207192407488679248973873791472097618773843054171413575211540) (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (120305449380510498871327471716871826214657253410337350698386015610207192407488679248973873791472097618773843054171413575211540 : Int) * (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 : Int) = (240610898761020997742654943433743652429314506820674701396772031220414384814977358497947747582944195237547686108342827150423080 : Int) * 1 * 8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) = N3.frac (240610898761020997742654943433743652429314506820674701396772031220414384814977358497947747582944195237547686108342827150423080) (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (61319501577202046186914859217116901883742866631850883310861425928761114320685244530490852030958004199351825824620327029199799286123196844849171084429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3862476765 : Int) * (11025303641107583400024748441594592826074709948378235152669798071461158721204218331843274891106699582310508056640625 : Int) * (61319501577202046186914859217116901883742866631850883310861425928761114320685244530490852030958004199351825824620327029199799286123196844849171084429 : Int) = (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125 : Int) * 278740383709 * 219987863836832895241448873559629321919837059959433318994984672749470181151723846536863820110061180985456450728675735021031032866924756081 := rfl
  have hBridge31 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) = N3.frac (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125) (61319501577202046186914859217116901883742866631850883310861425928761114320685244530490852030958004199351825824620327029199799286123196844849171084429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278740383709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3862476765 : Int) * (3862476765 : Int) * (77696201510240552596681 : Int) = (14918726760164865225 : Int) * 278740383709 * 278740383709 := rfl
  have hBridge36 : (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) = N3.frac (14918726760164865225) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G028082P01LogY ^ 2) = (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogY) := pow_two q11EdgeS001G028082P01LogY
  have hBridge38 : (q11EdgeS001G028082P01LogY ^ 2) = N3.frac (14918726760164865225) (77696201510240552596681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77696201510240552596681 - (14918726760164865225 : Int) * 1) * (77696201510240552596681 : Int) = (77681282783480387731456 : Int) * 1 * 77696201510240552596681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2)) = N3.frac (77681282783480387731456) (77696201510240552596681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (61319501577202046186914859217116901883742866631850883310861425928761114320685244530490852030958004199351825824620327029199799286123196844849171084429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77696201510240552596681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61307727399426068274545458228958677315635380341383514419436694333310837324706989478760786848282149345219259588232261265554208747679024509829097979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77681282783480387731456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125 : Int) * 77696201510240552596681 * (61307727399426068274545458228958677315635380341383514419436694333310837324706989478760786848282149345219259588232261265554208747679024509829097979904 : Int) = (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125 : Int) * 61319501577202046186914859217116901883742866631850883310861425928761114320685244530490852030958004199351825824620327029199799286123196844849171084429 * (77681282783480387731456 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))) = N3.frac (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125) (61307727399426068274545458228958677315635380341383514419436694333310837324706989478760786848282149345219259588232261265554208747679024509829097979904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (61307727399426068274545458228958677315635380341383514419436694333310837324706989478760786848282149345219259588232261265554208747679024509829097979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125 : Int) * (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) = (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125 : Int) * 1 * 61307727399426068274545458228958677315635380341383514419436694333310837324706989478760786848282149345219259588232261265554208747679024509829097979904 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2)))) = N3.frac (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125) (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G028082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G028082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G028082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G028082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1130411441897 : Int) * 137438953472 - (141301430237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G028082P01LogUp - q11EdgeS001G028082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130411441896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141301430237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1130411441896 : Int) = (1 : Int) * 1099511627776 * (141301430237 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G028082P01LogUp - q11EdgeS001G028082P01LogDown) / q11EdgeS001G028082P01LogDown) = N3.frac (1) (1130411441896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((240610898761020997742654943433743652429314506820674701396772031220414384814977358497947747582944195237547686108342827150423080 : Int) * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 - (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125 : Int) * 8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399) * (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) = (849589239429192863057565573214199397235505070136581729533908223447653908348763897252640098223449605232477774344616548074269041882168285203428985715 : Int) * 8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) = N3.frac (849589239429192863057565573214199397235505070136581729533908223447653908348763897252640098223449605232477774344616548074269041882168285203428985715) (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G028082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((849589239429192863057565573214199397235505070136581729533908223447653908348763897252640098223449605232477774344616548074269041882168285203428985715 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952) * (14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 : Int) = (20668443504752674147782771241488850034782626276590592415363436298636628051146290453227881011599818043564694590398012108400706061777854485773129459469859741624524559 : Int) * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) + ((q11EdgeS001G028082P01LogK : Rat) * L2.lo)) = N3.frac (20668443504752674147782771241488850034782626276590592415363436298636628051146290453227881011599818043564694590398012108400706061777854485773129459469859741624524559) (14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((240610898761020997742654943433743652429314506820674701396772031220414384814977358497947747582944195237547686108342827150423080 : Int) * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 + (42584979140847939747895291280629074340349253329725282708893322768260535160628406126731708888407532272509542384119718017578125 : Int) * 8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399) * (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) = (849589239429192863057650743172481093115000860719142987682588921954313358914181683898176619293770862044731237762393363138814060966936524639464141965 : Int) * 8681434925236593671693393260227050486678956972296281933381599427150883978009693598995410935927883249221020602234479523719013399 * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) = N3.frac (849589239429192863057650743172481093115000860719142987682588921954313358914181683898176619293770862044731237762393363138814060966936524639464141965) (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130411441896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((849589239429192863057650743172481093115000860719142987682588921954313358914181683898176619293770862044731237762393363138814060966936524639464141965 : Int) * 1130411441896 + (1 : Int) * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952) * (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) = (849589239456310302393100470359654682200049587537198990480700710264327628170752870184025359060073282716651972285964636565969925750903665615530177677 : Int) * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 * 1130411441896 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) + ((q11EdgeS001G028082P01LogUp - q11EdgeS001G028082P01LogDown) / q11EdgeS001G028082P01LogDown)) = N3.frac (849589239456310302393100470359654682200049587537198990480700710264327628170752870184025359060073282716651972285964636565969925750903665615530177677) (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G028082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((849589239456310302393100470359654682200049587537198990480700710264327628170752870184025359060073282716651972285964636565969925750903665615530177677 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952) * (14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 : Int) = (20668443504765604750522507142627575960819027059952778817809433473451833260039792529979921921443897379236565291610718787667120772517451635468361565063388024033157361 : Int) * 30653863699713034137272729114479338657817690170691757209718347166655418662353494739380393424141074672609629794116130632777104373839512254914548989952 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) + ((q11EdgeS001G028082P01LogUp - q11EdgeS001G028082P01LogDown) / q11EdgeS001G028082P01LogDown)) + ((q11EdgeS001G028082P01LogK : Rat) * L2.hi)) = N3.frac (20668443504765604750522507142627575960819027059952778817809433473451833260039792529979921921443897379236565291610718787667120772517451635468361565063388024033157361) (14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554720358700 : Int) * 14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 ≤ (20668443504752674147782771241488850034782626276590592415363436298636628051146290453227881011599818043564694590398012108400706061777854485773129459469859741624524559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1609712111121745324133523195995588789368510194431652915335683818808560683446679803701656807471619661896102667337901286736376656118846802433302523991780468178550784 rfl
  have hInt114 : (20668443504752674147782771241488850034782626276590592415363436298636628051146290453227881011599818043564694590398012108400706061777854485773129459469859741624524559 : Int) * 1099511627776 < ((1554720358700 : Int)+1) * 14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13007189143395349353444796884990118807323427333554757802494186007820800785037004134982994292754341390335509439994390618083638475755005095242473476008219531821449215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) + ((q11EdgeS001G028082P01LogK : Rat) * L2.lo))) = N3.frac (1554720358700) 1099511627776 := root129_rdn_cert (1554720358700 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554720358702 : Int)-1) * 14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 < (20668443504765604750522507142627575960819027059952778817809433473451833260039792529979921921443897379236565291610718787667120772517451635468361565063388024033157361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210158923096476583941958042025886335555682186177023814069325218147779453835983777824738427908915915050148695048797554683012444139589632033722926201058589866459135 rfl
  have hInt118 : (20668443504765604750522507142627575960819027059952778817809433473451833260039792529979921921443897379236565291610718787667120772517451635468361565063388024033157361 : Int) * 1099511627776 ≤ (1554720358702 : Int) * 14616901254517094677578320080985707596691937527986410717829869826629361468483683938684651100225961052231612107332291904820015131873851897675776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13406742331420618093636362038959821261136255341809386903760544608481582014647700160859912672317045137181463412283494350137002687734262265642053073798941410133540864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) + ((q11EdgeS001G028082P01LogUp - q11EdgeS001G028082P01LogDown) / q11EdgeS001G028082P01LogDown)) + ((q11EdgeS001G028082P01LogK : Rat) * L2.hi))) = N3.frac (1554720358702) 1099511627776 := root129_rup_cert (1554720358702 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G028082P01LogPositive.lo = N3.frac (388680089675) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G028082P01LogPositive.hi = N3.frac (777360179351) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554720358700 : Int) * 274877906944 = (388680089675 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) + ((q11EdgeS001G028082P01LogK : Rat) * L2.lo))) = q11EdgeS001G028082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554720358702 : Int) * 549755813888 = (777360179351 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P01LogY * q11EdgeS001G028082P01LogP6) / ((1 : Rat) - (q11EdgeS001G028082P01LogY ^ 2))))) + ((q11EdgeS001G028082P01LogUp - q11EdgeS001G028082P01LogDown) / q11EdgeS001G028082P01LogDown)) + ((q11EdgeS001G028082P01LogK : Rat) * L2.hi))) = q11EdgeS001G028082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G028082P01LogValue : QI := ⟨((388680089675 : Rat) / 274877906944), ((777360179351 : Rat) / 549755813888)⟩
theorem q11EdgeS001G028082P01LogValue_exact : logI q11EdgeS001G028082P01LogArgument = q11EdgeS001G028082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P01LogArgument q11EdgeS001G028082P01LogK q11EdgeS001G028082P01LogPositive q11EdgeS001G028082P01LogValue q11EdgeS001G028082P01LogK_exact q11EdgeS001G028082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P01LogArgument = N3.frac (25844933723264501255072829568052415359746609) (6284615515778197606720145374033753506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6284615515778197606720145374033753506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6284615515778197606720145374033753506249999 rfl
  have hInt7 : (0 : Int) * 6284615515778197606720145374033753506250000 < (25844933723264501255072829568052415359746609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25844933723264501255072829568052415359746608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P01LogPositive.lo = N3.frac (388680089675) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G028082P01LogPositive.hi = N3.frac (777360179351) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G028082P01LogValue.lo = N3.frac (388680089675) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G028082P01LogValue.hi = N3.frac (777360179351) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (388680089675 : Int) * 274877906944 = (388680089675 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G028082P01LogPositive.lo = q11EdgeS001G028082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (777360179351 : Int) * 549755813888 = (777360179351 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G028082P01LogPositive.hi = q11EdgeS001G028082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P01AtanMagnitude : Rat := ((5074869006828678756103 : Rat) / 301061931825000000000)
def q11EdgeS001G028082P01AtanReduced : Rat := ((301061931825000000000 : Rat) / 5074869006828678756103)
def q11EdgeS001G028082P01AtanRatio : Rat := ((301061931825000000000 : Rat) / 5074869006828678756103)
def q11EdgeS001G028082P01AtanDown : Rat := ((65227515089 : Rat) / 1099511627776)
def q11EdgeS001G028082P01AtanUp : Rat := ((32613757545 : Rat) / 549755813888)
def q11EdgeS001G028082P01AtanIndex : Nat := 0
theorem q11EdgeS001G028082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P01AtanArgument = q11EdgeS001G028082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P01AtanArgument = N3.frac (5074869006828678756103) (301061931825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (301061931825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301061931824999999999 rfl
  have hInt5 : (0 : Int) * 301061931825000000000 ≤ (5074869006828678756103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074869006828678756103 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P01AtanMagnitude = N3.frac (5074869006828678756103) (301061931825000000000) := rfl
  have hInt8 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074869006828678756103 : Int) * 301061931825000000000 = (5074869006828678756103 : Int) * 301061931825000000000 := rfl
  have hBridge11 : q11EdgeS001G028082P01AtanArgument = q11EdgeS001G028082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P01AtanMagnitude = q11EdgeS001G028082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P01AtanMagnitude = N3.frac (5074869006828678756103) (301061931825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (301061931825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301061931824999999999 rfl
  have hInt5 : (1 : Int) * 301061931825000000000 < (5074869006828678756103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4773807075003678756102 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 301061931825000000000 * (5074869006828678756103 : Int) = (301061931825000000000 : Int) * 1 * (5074869006828678756103 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P01AtanMagnitude) = N3.frac (301061931825000000000) (5074869006828678756103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P01AtanReduced = N3.frac (301061931825000000000) (5074869006828678756103) := rfl
  have hInt14 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (301061931825000000000 : Int) * 5074869006828678756103 = (301061931825000000000 : Int) * 5074869006828678756103 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P01AtanMagnitude) = q11EdgeS001G028082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P01AtanIndex_exact : atIdx q11EdgeS001G028082P01AtanReduced = q11EdgeS001G028082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P01AtanReduced = N3.frac (301061931825000000000) (5074869006828678756103) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5074869006828678756103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074869006828678756102 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (301061931825000000000 : Int) * 8 < (1 : Int) * 5074869006828678756103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2666373552228678756102 rfl
  have hBridge13 : q11EdgeS001G028082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P01AtanIndex]
theorem q11EdgeS001G028082P01AtanRatio_exact : (q11EdgeS001G028082P01AtanReduced - (q11EdgeS001G028082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P01AtanReduced * ((q11EdgeS001G028082P01AtanIndex : Rat) / 4)) = q11EdgeS001G028082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P01AtanReduced = N3.frac (301061931825000000000) (5074869006828678756103) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((301061931825000000000 : Int) * 1 - (0 : Int) * 5074869006828678756103) * (5074869006828678756103 : Int) = (301061931825000000000 : Int) * 5074869006828678756103 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P01AtanReduced - ((q11EdgeS001G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (301061931825000000000) (5074869006828678756103) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301061931825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5074869006828678756103 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P01AtanReduced * ((q11EdgeS001G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P01AtanReduced * ((q11EdgeS001G028082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (301061931825000000000 : Int) * 1 * (5074869006828678756103 : Int) = (301061931825000000000 : Int) * 5074869006828678756103 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P01AtanReduced - ((q11EdgeS001G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P01AtanReduced * ((q11EdgeS001G028082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (301061931825000000000) (5074869006828678756103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P01AtanRatio = N3.frac (301061931825000000000) (5074869006828678756103) := rfl
  have hInt35 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5074869006828678756103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (301061931825000000000 : Int) * 5074869006828678756103 = (301061931825000000000 : Int) * 5074869006828678756103 := rfl
  have hBridge38 : ((q11EdgeS001G028082P01AtanReduced - ((q11EdgeS001G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P01AtanReduced * ((q11EdgeS001G028082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P01AtanDown_exact : rdn q11EdgeS001G028082P01AtanRatio = q11EdgeS001G028082P01AtanDown := by
  have hBridge1 : q11EdgeS001G028082P01AtanRatio = N3.frac (301061931825000000000) (5074869006828678756103) := rfl
  have hInt2 : 0 < (5074869006828678756103 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65227515089 : Int) * 5074869006828678756103 ≤ (301061931825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4676800769557816661833 rfl
  have hInt4 : (301061931825000000000 : Int) * 1099511627776 < ((65227515089 : Int)+1) * 5074869006828678756103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398068237270862094269 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P01AtanRatio) = N3.frac (65227515089) 1099511627776 := root129_rdn_cert (65227515089 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65227515089 : Int) * 1099511627776 = (65227515089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P01AtanRatio) = q11EdgeS001G028082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P01AtanUp_exact : rup q11EdgeS001G028082P01AtanRatio = q11EdgeS001G028082P01AtanUp := by
  have hBridge1 : q11EdgeS001G028082P01AtanRatio = N3.frac (301061931825000000000) (5074869006828678756103) := rfl
  have hInt2 : 0 < (5074869006828678756103 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65227515090 : Int)-1) * 5074869006828678756103 < (301061931825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4676800769557816661832 rfl
  have hInt4 : (301061931825000000000 : Int) * 1099511627776 ≤ (65227515090 : Int) * 5074869006828678756103 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398068237270862094270 rfl
  have hBridge5 : (rup q11EdgeS001G028082P01AtanRatio) = N3.frac (65227515090) 1099511627776 := root129_rup_cert (65227515090 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P01AtanUp = N3.frac (32613757545) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65227515090 : Int) * 549755813888 = (32613757545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P01AtanRatio) = q11EdgeS001G028082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P01AtanH0 : Rat := ((812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543 : Rat) / (315 * 2 ^ 400))
def q11EdgeS001G028082P01AtanH1 : Rat := ((223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457 : Rat) / (315 * 2 ^ 320))
def q11EdgeS001G028082P01AtanH2 : Rat := ((111032312200872251197949229013755630461787545507950205762732226858361298063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G028082P01AtanH3 : Rat := ((13117613696672177115609459019832038162047313340765 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G028082P01AtanH4 : Rat := ((1205444759748977219787877 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G028082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P01AtanP1 : Rat := ((4254628724685722677921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082P01AtanP2 : Rat := ((18101865584920858980831989996623147500882241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082P01AtanP3 : Rat := ((77016717288004207630859070514901221349610306351451233008591700961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082P01AtanP4 : Rat := ((327677537654542192042527812074788591247965093447972412084669524179977854547873349182081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082P01AtanP5 : Rat := ((1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082P01AtanP6 : Rat := ((5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082P01AtanH6_exact : hsum (-q11EdgeS001G028082P01AtanDown ^ 2) 6 0 = q11EdgeS001G028082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge8 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (-4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P01AtanH5_exact : hsum (-q11EdgeS001G028082P01AtanDown ^ 2) 5 1 = q11EdgeS001G028082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge8 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (-4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4254628724685722677921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH6)) = q11EdgeS001G028082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P01AtanDown ^ 2) 5 0 q11EdgeS001G028082P01AtanH6 q11EdgeS001G028082P01AtanH5 q11EdgeS001G028082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d70ef8fd979ffce4 : q11EdgeS001G028082P01AtanH4 = N3.frac (1205444759748977219787877) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanH4_exact : hsum (-q11EdgeS001G028082P01AtanDown ^ 2) 4 2 = q11EdgeS001G028082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge8 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (-4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P01AtanH4 = N3.frac (1205444759748977219787877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d70ef8fd979ffce4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4254628724685722677921 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-386784429516883879811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH5) = N3.frac (-386784429516883879811) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-386784429516883879811 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1205444759748977219787877 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH5)) = N3.frac (1205444759748977219787877) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1205444759748977219787877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1205444759748977219787877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH5)) = q11EdgeS001G028082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P01AtanDown ^ 2) 4 1 q11EdgeS001G028082P01AtanH5 q11EdgeS001G028082P01AtanH4 q11EdgeS001G028082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c31d5e9dac318c22 : q11EdgeS001G028082P01AtanH3 = N3.frac (13117613696672177115609459019832038162047313340765) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanH3_exact : hsum (-q11EdgeS001G028082P01AtanDown ^ 2) 3 3 = q11EdgeS001G028082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge8 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (-4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P01AtanH3 = N3.frac (13117613696672177115609459019832038162047313340765) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c31d5e9dac318c22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P01AtanH4 = N3.frac (1205444759748977219787877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d70ef8fd979ffce4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4254628724685722677921 : Int) * (1205444759748977219787877 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-5128719900849878317672067802072716408011363717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH4) = N3.frac (-5128719900849878317672067802072716408011363717) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-5128719900849878317672067802072716408011363717 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13117613696672177115609459019832038162047313340765 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH4)) = N3.frac (13117613696672177115609459019832038162047313340765) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13117613696672177115609459019832038162047313340765 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13117613696672177115609459019832038162047313340765 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH4)) = q11EdgeS001G028082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P01AtanDown ^ 2) 3 2 q11EdgeS001G028082P01AtanH4 q11EdgeS001G028082P01AtanH3 q11EdgeS001G028082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b3f7879f9d435d0 : q11EdgeS001G028082P01AtanH2 = N3.frac (111032312200872251197949229013755630461787545507950205762732226858361298063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanH2_exact : hsum (-q11EdgeS001G028082P01AtanDown ^ 2) 2 4 = q11EdgeS001G028082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge8 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (-4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P01AtanH2 = N3.frac (111032312200872251197949229013755630461787545507950205762732226858361298063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b3f7879f9d435d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P01AtanH3 = N3.frac (13117613696672177115609459019832038162047313340765) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c31d5e9dac318c22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4254628724685722677921 : Int) * (13117613696672177115609459019832038162047313340765 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-55810576033192313159702706609647207068787999042757719785792764614749565 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH3) = N3.frac (-55810576033192313159702706609647207068787999042757719785792764614749565) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-55810576033192313159702706609647207068787999042757719785792764614749565 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111032312200872251197949229013755630461787545507950205762732226858361298063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH3)) = N3.frac (111032312200872251197949229013755630461787545507950205762732226858361298063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111032312200872251197949229013755630461787545507950205762732226858361298063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111032312200872251197949229013755630461787545507950205762732226858361298063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH3)) = q11EdgeS001G028082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P01AtanDown ^ 2) 2 3 q11EdgeS001G028082P01AtanH3 q11EdgeS001G028082P01AtanH2 q11EdgeS001G028082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97f97e2612268daf : q11EdgeS001G028082P01AtanH1 = N3.frac (223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanH1_exact : hsum (-q11EdgeS001G028082P01AtanDown ^ 2) 1 5 = q11EdgeS001G028082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge8 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (-4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P01AtanH1 = N3.frac (223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97f97e2612268daf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P01AtanH2 = N3.frac (111032312200872251197949229013755630461787545507950205762732226858361298063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b3f7879f9d435d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4254628724685722677921 : Int) * (111032312200872251197949229013755630461787545507950205762732226858361298063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-472401264858104112259480841019056442062160496169330753366108130403211967251728551689506030167023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH2) = N3.frac (-472401264858104112259480841019056442062160496169330753366108130403211967251728551689506030167023) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-472401264858104112259480841019056442062160496169330753366108130403211967251728551689506030167023 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH2)) = N3.frac (223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH2)) = q11EdgeS001G028082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P01AtanDown ^ 2) 1 4 q11EdgeS001G028082P01AtanH2 q11EdgeS001G028082P01AtanH1 q11EdgeS001G028082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_70ff237540e14c0c : q11EdgeS001G028082P01AtanH0 = N3.frac (812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanH0_exact : hsum (-q11EdgeS001G028082P01AtanDown ^ 2) 0 6 = q11EdgeS001G028082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge8 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (-4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P01AtanH0 = N3.frac (812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70ff237540e14c0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P01AtanH1 = N3.frac (223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97f97e2612268daf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4254628724685722677921 : Int) * (223806237506837454539217798306783915591221814351279210091073260690929859239715529200721513098173457 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-952212446860425793000212159042376937107197299694650599894782440259594588008552257919687828913999450773613448307802142897 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH1) = N3.frac (-952212446860425793000212159042376937107197299694650599894782440259594588008552257919687828913999450773613448307802142897) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-952212446860425793000212159042376937107197299694650599894782440259594588008552257919687828913999450773613448307802142897 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH1)) = N3.frac (812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P01AtanDown ^ 2)) * q11EdgeS001G028082P01AtanH1)) = q11EdgeS001G028082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P01AtanDown ^ 2) 0 5 q11EdgeS001G028082P01AtanH1 q11EdgeS001G028082P01AtanH0 q11EdgeS001G028082P01AtanH1_exact hBridge33
theorem q11EdgeS001G028082P01AtanP0_exact : (q11EdgeS001G028082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_12452db794bf3b57 : q11EdgeS001G028082P01AtanP1 = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanP1_exact : (q11EdgeS001G028082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P01AtanP1 = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12452db794bf3b57
  have hBridge2 : q11EdgeS001G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge10 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4254628724685722677921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P01AtanP0 * (q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4254628724685722677921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4254628724685722677921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P01AtanP0 * (q11EdgeS001G028082P01AtanDown ^ 2)) = q11EdgeS001G028082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01AtanDown ^ 2) 0 q11EdgeS001G028082P01AtanP0 q11EdgeS001G028082P01AtanP1 q11EdgeS001G028082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4845010317da3bc9 : q11EdgeS001G028082P01AtanP2 = N3.frac (18101865584920858980831989996623147500882241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanP2_exact : (q11EdgeS001G028082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P01AtanP2 = N3.frac (18101865584920858980831989996623147500882241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4845010317da3bc9
  have hBridge2 : q11EdgeS001G028082P01AtanP1 = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12452db794bf3b57
  have hBridge3 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge10 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4254628724685722677921 : Int) * (4254628724685722677921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18101865584920858980831989996623147500882241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P01AtanP1 * (q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (18101865584920858980831989996623147500882241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18101865584920858980831989996623147500882241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18101865584920858980831989996623147500882241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P01AtanP1 * (q11EdgeS001G028082P01AtanDown ^ 2)) = q11EdgeS001G028082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01AtanDown ^ 2) 1 q11EdgeS001G028082P01AtanP1 q11EdgeS001G028082P01AtanP2 q11EdgeS001G028082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bbf0c194c6f902f8 : q11EdgeS001G028082P01AtanP3 = N3.frac (77016717288004207630859070514901221349610306351451233008591700961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanP3_exact : (q11EdgeS001G028082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P01AtanP3 = N3.frac (77016717288004207630859070514901221349610306351451233008591700961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bbf0c194c6f902f8
  have hBridge2 : q11EdgeS001G028082P01AtanP2 = N3.frac (18101865584920858980831989996623147500882241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4845010317da3bc9
  have hBridge3 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge10 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18101865584920858980831989996623147500882241 : Int) * (4254628724685722677921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (77016717288004207630859070514901221349610306351451233008591700961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P01AtanP2 * (q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (77016717288004207630859070514901221349610306351451233008591700961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77016717288004207630859070514901221349610306351451233008591700961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (77016717288004207630859070514901221349610306351451233008591700961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P01AtanP2 * (q11EdgeS001G028082P01AtanDown ^ 2)) = q11EdgeS001G028082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01AtanDown ^ 2) 2 q11EdgeS001G028082P01AtanP2 q11EdgeS001G028082P01AtanP3 q11EdgeS001G028082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c36a8b5485643a93 : q11EdgeS001G028082P01AtanP4 = N3.frac (327677537654542192042527812074788591247965093447972412084669524179977854547873349182081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanP4_exact : (q11EdgeS001G028082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P01AtanP4 = N3.frac (327677537654542192042527812074788591247965093447972412084669524179977854547873349182081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c36a8b5485643a93
  have hBridge2 : q11EdgeS001G028082P01AtanP3 = N3.frac (77016717288004207630859070514901221349610306351451233008591700961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bbf0c194c6f902f8
  have hBridge3 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge10 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77016717288004207630859070514901221349610306351451233008591700961 : Int) * (4254628724685722677921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (327677537654542192042527812074788591247965093447972412084669524179977854547873349182081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P01AtanP3 * (q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (327677537654542192042527812074788591247965093447972412084669524179977854547873349182081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (327677537654542192042527812074788591247965093447972412084669524179977854547873349182081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (327677537654542192042527812074788591247965093447972412084669524179977854547873349182081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P01AtanP3 * (q11EdgeS001G028082P01AtanDown ^ 2)) = q11EdgeS001G028082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01AtanDown ^ 2) 3 q11EdgeS001G028082P01AtanP3 q11EdgeS001G028082P01AtanP4 q11EdgeS001G028082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aab70178775682fe : q11EdgeS001G028082P01AtanP5 = N3.frac (1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanP5_exact : (q11EdgeS001G028082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P01AtanP5 = N3.frac (1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aab70178775682fe
  have hBridge2 : q11EdgeS001G028082P01AtanP4 = N3.frac (327677537654542192042527812074788591247965093447972412084669524179977854547873349182081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c36a8b5485643a93
  have hBridge3 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge10 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (327677537654542192042527812074788591247965093447972412084669524179977854547873349182081 : Int) * (4254628724685722677921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P01AtanP4 * (q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P01AtanP4 * (q11EdgeS001G028082P01AtanDown ^ 2)) = q11EdgeS001G028082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01AtanDown ^ 2) 4 q11EdgeS001G028082P01AtanP4 q11EdgeS001G028082P01AtanP5 q11EdgeS001G028082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0363218e39a721d : q11EdgeS001G028082P01AtanP6 = N3.frac (5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanP6_exact : (q11EdgeS001G028082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P01AtanP6 = N3.frac (5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0363218e39a721d
  have hBridge2 : q11EdgeS001G028082P01AtanP5 = N3.frac (1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aab70178775682fe
  have hBridge3 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65227515089 : Int) * (65227515089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4254628724685722677921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P01AtanDown ^ 2) = (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanDown) := pow_two q11EdgeS001G028082P01AtanDown
  have hBridge10 : (q11EdgeS001G028082P01AtanDown ^ 2) = N3.frac (4254628724685722677921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1394146264139302717949095044138953204565132365053581311236074331325975653954267260535207670391327698347533601 : Int) * (4254628724685722677921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P01AtanP5 * (q11EdgeS001G028082P01AtanDown ^ 2)) = N3.frac (5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P01AtanP5 * (q11EdgeS001G028082P01AtanDown ^ 2)) = q11EdgeS001G028082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P01AtanDown ^ 2) 5 q11EdgeS001G028082P01AtanP5 q11EdgeS001G028082P01AtanP6 q11EdgeS001G028082P01AtanP5_exact hBridge19
def q11EdgeS001G028082P01AtanSeries : QI := ⟨((832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Rat) / (4095 * 2 ^ 520)), ((832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G028082P01AtanShifted : QI := ⟨((832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Rat) / (4095 * 2 ^ 520)), ((832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G028082P01AtanPositive : QI := ⟨((405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937 : Rat) / (78105926513671875 * 2 ^ 520)), ((405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G028082P01AtanValue : QI := ⟨((1661957669321 : Rat) / 1099511627776), ((1661957669323 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8febdf9a95aa7809 : q11EdgeS001G028082P01AtanSeries.lo = N3.frac (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_429db75ec52a34e0 : q11EdgeS001G028082P01AtanSeries.hi = N3.frac (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanSeries_exact : atser q11EdgeS001G028082P01AtanRatio = q11EdgeS001G028082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P01AtanRatio q11EdgeS001G028082P01AtanDown q11EdgeS001G028082P01AtanUp q11EdgeS001G028082P01AtanH0 q11EdgeS001G028082P01AtanP6 q11EdgeS001G028082P01AtanSeries
    q11EdgeS001G028082P01AtanDown_exact q11EdgeS001G028082P01AtanUp_exact q11EdgeS001G028082P01AtanH0_exact q11EdgeS001G028082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P01AtanDown = N3.frac (65227515089) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P01AtanUp = N3.frac (32613757545) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082P01AtanH0 = N3.frac (812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70ff237540e14c0c
  have hBridge7 : q11EdgeS001G028082P01AtanP6 = N3.frac (5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0363218e39a721d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65227515089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65227515089 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (65227515089 : Int) * (812456499150515779948614327021906363476750127441510755941762914870044406347296424050418598454329417451535885723107658270543 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (52994518557496383718730844660462977757224837438373815798147136934946443989118324874104421627446004154196636912228984455813299176723327 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanH0) = N3.frac (52994518557496383718730844660462977757224837438373815798147136934946443989118324874104421627446004154196636912228984455813299176723327) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65227515089 : Int) * (5931574741820366190776650614537365358060172776283127933482955728450908481734767113263455526511606349330824924695287151403248323521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (386901880973619215036389430588617121647175807534954748617376883101850619588112602776293017387816242684604587828379131395343207546079981108369 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanP6) = N3.frac (386901880973619215036389430588617121647175807534954748617376883101850619588112602776293017387816242684604587828379131395343207546079981108369) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (386901880973619215036389430588617121647175807534954748617376883101850619588112602776293017387816242684604587828379131395343207546079981108369 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (386901880973619215036389430588617121647175807534954748617376883101850619588112602776293017387816242684604587828379131395343207546079981108369 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanP6) / (13 : Rat)) = N3.frac (386901880973619215036389430588617121647175807534954748617376883101850619588112602776293017387816242684604587828379131395343207546079981108369) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((52994518557496383718730844660462977757224837438373815798147136934946443989118324874104421627446004154196636912228984455813299176723327 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (386901880973619215036389430588617121647175807534954748617376883101850619588112602776293017387816242684604587828379131395343207546079981108369 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanH0) - ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanP6) / (13 : Rat))) = N3.frac (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((52994518557496383718730844660462977757224837438373815798147136934946443989118324874104421627446004154196636912228984455813299176723327 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (386901880973619215036389430588617121647175807534954748617376883101850619588112602776293017387816242684604587828379131395343207546079981108369 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (832863743168652011135543585580867503881219157050513889575805288562971560490814554186040461221952028319330592553234016695573153457338526999093707194721761314411 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanH0) + ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanP6) / (13 : Rat))) = N3.frac (832863743168652011135543585580867503881219157050513889575805288562971560490814554186040461221952028319330592553234016695573153457338526999093707194721761314411) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32613757545 : Int) * 1099511627776 - (65227515089 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082P01AtanUp - q11EdgeS001G028082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((832863743168652011135543585580867503881219157050513889575805288562971560490814554186040461221952028319330592553234016695573153457338526999093707194721761314411 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanH0) + ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P01AtanUp - q11EdgeS001G028082P01AtanDown)) = N3.frac (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P01AtanSeries.lo = N3.frac (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8febdf9a95aa7809
  have hBridge52 : q11EdgeS001G028082P01AtanSeries.hi = N3.frac (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_429db75ec52a34e0
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanH0) - ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanP6) / (13 : Rat))) = q11EdgeS001G028082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanH0) + ((q11EdgeS001G028082P01AtanDown * q11EdgeS001G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P01AtanUp - q11EdgeS001G028082P01AtanDown)) = q11EdgeS001G028082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a76b888ba2e92a6e : q11EdgeS001G028082P01AtanShifted.lo = N3.frac (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a64d06fa55aef93 : q11EdgeS001G028082P01AtanShifted.hi = N3.frac (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanShifted_exact : atanS q11EdgeS001G028082P01AtanReduced = q11EdgeS001G028082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P01AtanReduced q11EdgeS001G028082P01AtanRatio q11EdgeS001G028082P01AtanIndex q11EdgeS001G028082P01AtanSeries q11EdgeS001G028082P01AtanShifted
    q11EdgeS001G028082P01AtanIndex_exact q11EdgeS001G028082P01AtanRatio_exact q11EdgeS001G028082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P01AtanSeries.lo = N3.frac (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8febdf9a95aa7809
  have hBridge5 : q11EdgeS001G028082P01AtanSeries.hi = N3.frac (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_429db75ec52a34e0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P01AtanSeries.lo) = N3.frac (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P01AtanSeries.hi) = N3.frac (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P01AtanShifted.lo = N3.frac (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a76b888ba2e92a6e
  have hBridge17 : q11EdgeS001G028082P01AtanShifted.hi = N3.frac (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a64d06fa55aef93
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P01AtanSeries.lo) = q11EdgeS001G028082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P01AtanSeries.hi) = q11EdgeS001G028082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c4766bfef573344c : q11EdgeS001G028082P01AtanPositive.lo = N3.frac (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e4426629c6d6ab9 : q11EdgeS001G028082P01AtanPositive.hi = N3.frac (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P01AtanPositive_exact : atanP q11EdgeS001G028082P01AtanMagnitude = q11EdgeS001G028082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P01AtanMagnitude q11EdgeS001G028082P01AtanReduced q11EdgeS001G028082P01AtanShifted q11EdgeS001G028082P01AtanPositive
    q11EdgeS001G028082P01AtanReduced_exact q11EdgeS001G028082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P01AtanMagnitude = N3.frac (5074869006828678756103) (301061931825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (301061931825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301061931824999999999 rfl
  have hInt7 : (1 : Int) * 301061931825000000000 < (5074869006828678756103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4773807075003678756102 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P01AtanShifted.lo = N3.frac (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a76b888ba2e92a6e
  have hBridge24 : q11EdgeS001G028082P01AtanShifted.hi = N3.frac (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a64d06fa55aef93
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (832863743181435571449087573768375144537222173072554398970018345425739808240480451456507401436344681811375592175133507978515313578095386459500392723051019585131 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P01AtanShifted.hi) = N3.frac (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (832863743168651767387358572200762030955877886221727251855046541541479931543378200020150120711012279254729638229001125394682821578485747932872953164333663041941 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P01AtanShifted.lo) = N3.frac (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P01AtanPositive.lo = N3.frac (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4766bfef573344c
  have hBridge46 : q11EdgeS001G028082P01AtanPositive.hi = N3.frac (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e4426629c6d6ab9
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P01AtanShifted.hi) = q11EdgeS001G028082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P01AtanShifted.lo) = q11EdgeS001G028082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P01AtanValue_exact : atanI q11EdgeS001G028082P01AtanArgument = q11EdgeS001G028082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P01AtanArgument q11EdgeS001G028082P01AtanMagnitude q11EdgeS001G028082P01AtanPositive q11EdgeS001G028082P01AtanValue
    q11EdgeS001G028082P01AtanMagnitude_exact q11EdgeS001G028082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P01AtanArgument = N3.frac (5074869006828678756103) (301061931825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (301061931825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301061931824999999999 rfl
  have hInt7 : (0 : Int) * 301061931825000000000 ≤ (5074869006828678756103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074869006828678756103 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P01AtanPositive.lo = N3.frac (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4766bfef573344c
  have hBridge10 : q11EdgeS001G028082P01AtanPositive.hi = N3.frac (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e4426629c6d6ab9
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1661957669321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 160459634166517303111296221975583682911490035979349203465720676707134521853984388761186448758495310142428505682293940672740599626853417890764861898351504843646613522703450112 rfl
  have hInt13 : (405230257116883276163436529346593950330253818718679150381898343537152939120238030580755813748366233296480707482509230657888476023136470388380376864535453486469524438910999937 : Int) * 1099511627776 < ((1661957669321 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107631056620176716042784014194596687655052947591577802792960886339938836071558457283753371802996240328229113747753229142914293684254595800302744511218389556353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P01AtanPositive.lo) = N3.frac (1661957669321) 1099511627776 := root129_rdn_cert (1661957669321 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1661957669323 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 160464747410298434004796884547569066040733241638708457757580692014682497558674974021149041378273244539799715059055643800280678112046313413909405159540748816898041201645584383 rfl
  have hInt17 : (405230257117127107876769799755476095840707452909837882036576071193888873679598116470567697275461377690215651983764342802175825018106409120733253068279663838112537947033068159 : Int) * 1099511627776 ≤ (1661957669323 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107625943376395585149283351622611304525809741932218548501100871032390860366867872023790779183218305930857904370991526015374215199061700277158201250029145583101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G028082P01AtanPositive.hi) = N3.frac (1661957669323) 1099511627776 := root129_rup_cert (1661957669323 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P01AtanValue.lo = N3.frac (1661957669321) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G028082P01AtanValue.hi = N3.frac (1661957669323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661957669321 : Int) * 1099511627776 = (1661957669321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P01AtanPositive.lo) = q11EdgeS001G028082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661957669323 : Int) * 1099511627776 = (1661957669323 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P01AtanPositive.hi) = q11EdgeS001G028082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P01 : EV := ⟨⟨((-56569771693 : Rat) / 137438953472), ((-113139543385 : Rat) / 274877906944)⟩, ⟨((388680089675 : Rat) / 549755813888), ((777360179351 : Rat) / 1099511627776)⟩, ⟨((1661957669321 : Rat) / 1099511627776), ((1661957669323 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G028082P01AtU_exact : edge q11EdgeS001G028082P01U q11EdgeS001G028082Y = q11EdgeS001G028082P01 := by
  refine q11Edge082_exact q11EdgeS001G028082P01U q11EdgeS001G028082Y q11EdgeS001G028082P01LogArgument q11EdgeS001G028082P01AtanArgument q11EdgeS001G028082P01LogValue q11EdgeS001G028082P01AtanValue q11EdgeS001G028082P01
    q11EdgeS001G028082P01LogArgument_exact q11EdgeS001G028082P01AtanArgument_exact q11EdgeS001G028082P01LogValue_exact q11EdgeS001G028082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P01U = N3.frac (5074869006828678756103) (2506913543738235422500) := rfl
  have hBridge5 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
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
  have hInt17 : 0 < (2506913543738235422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506913543738235422499 rfl
  have hInt18 : (0 : Int) * 2506913543738235422500 ≤ (5074869006828678756103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074869006828678756103 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P01LogValue.lo = N3.frac (388680089675) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G028082P01LogValue.hi = N3.frac (777360179351) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (388680089675 : Int) * (549755813888 : Int) = (388680089675 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.lo) = N3.frac (388680089675) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (777360179351 : Int) * (1099511627776 : Int) = (777360179351 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.hi) = N3.frac (777360179351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P01AtanValue.lo = N3.frac (1661957669321) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G028082P01AtanValue.hi = N3.frac (1661957669323) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((388680089675 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161075724213 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.lo) - (1 : Rat)) = N3.frac (-161075724213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5074869006828678756103 : Int) * (-161075724213 : Int) * (1378190295584663900721439047680000 : Int) = (-817438200561037473057218718621939 : Int) * 2506913543738235422500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.lo) - (1 : Rat))) = N3.frac (-817438200561037473057218718621939) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (1661957669321 : Int) * (8613689347404149379508994048 : Int) = (1563600582928608737627578125 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P01AtanValue.lo) = N3.frac (1563600582928608737627578125) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-817438200561037473057218718621939 : Int) * 8613689347404149379508994048 + (1563600582928608737627578125 : Int) * 1378190295584663900721439047680000) * (1378190295584663900721439047680000 : Int) = (-567262107292460075036806218621939 : Int) * 1378190295584663900721439047680000 * 8613689347404149379508994048 := rfl
  have hBridge57 : ((q11EdgeS001G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P01AtanValue.lo)) = N3.frac (-567262107292460075036806218621939) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((777360179351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-322151448425 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.hi) - (1 : Rat)) = N3.frac (-322151448425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110255223646773112057715123814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5074869006828678756103 : Int) * (-322151448425 : Int) * (110255223646773112057715123814400 : Int) = (-65395056044680003084304350339511 : Int) * 2506913543738235422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.hi) - (1 : Rat))) = N3.frac (-65395056044680003084304350339511) (110255223646773112057715123814400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (1661957669323 : Int) * (8613689347404149379508994048 : Int) = (1563600582930490374701484375 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P01AtanValue.hi) = N3.frac (1563600582930490374701484375) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110255223646773112057715123814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110255223646773112057715123814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65395056044680003084304350339511 : Int) * 8613689347404149379508994048 + (1563600582930490374701484375 : Int) * 110255223646773112057715123814400) * (110255223646773112057715123814400 : Int) = (-45380968583169726288125350339511 : Int) * 110255223646773112057715123814400 * 8613689347404149379508994048 := rfl
  have hBridge77 : ((q11EdgeS001G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P01AtanValue.hi)) = N3.frac (-45380968583169726288125350339511) (110255223646773112057715123814400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1378190295584663900721439047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-452558173544 : Int) * 1378190295584663900721439047680000 ≤ (-567262107292460075036806218621939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1084245332395090792096057142542336 rfl
  have hInt80 : (-567262107292460075036806218621939 : Int) * 1099511627776 < ((-452558173544 : Int)+1) * 1378190295584663900721439047680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293944963189573108625381905137663 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P01AtanValue.lo))) = N3.frac (-452558173544) 1099511627776 := root129_rdn_cert (-452558173544 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110255223646773112057715123814400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-452558173540 : Int)-1) * 110255223646773112057715123814400 < (-45380968583169726288125350339511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5650742526998279811523216932863 rfl
  have hInt84 : (-45380968583169726288125350339511 : Int) * 1099511627776 ≤ (-452558173540 : Int) * 110255223646773112057715123814400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104604481119774832246191906881536 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P01AtanValue.hi))) = N3.frac (-452558173540) 1099511627776 := root129_rup_cert (-452558173540 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P01.g.lo = N3.frac (-56569771693) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-452558173544 : Int) * 137438953472 = (-56569771693 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P01AtanValue.lo))) = q11EdgeS001G028082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P01.g.hi = N3.frac (-113139543385) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-452558173540 : Int) * 274877906944 = (-113139543385 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P01AtanValue.hi))) = q11EdgeS001G028082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P01.l.lo = N3.frac (388680089675) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (388680089675 : Int) * 549755813888 = (388680089675 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.lo) = q11EdgeS001G028082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P01.l.hi = N3.frac (777360179351) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (777360179351 : Int) * 1099511627776 = (777360179351 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P01LogValue.hi) = q11EdgeS001G028082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P01.a.lo = N3.frac (1661957669321) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1661957669321 : Int) * 1099511627776 = (1661957669321 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G028082P01AtanValue.lo = q11EdgeS001G028082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P01.a.hi = N3.frac (1661957669323) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1661957669323 : Int) * 1099511627776 = (1661957669323 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G028082P01AtanValue.hi = q11EdgeS001G028082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P01_exact : edge (q11EdgeS001G028082X - pinnedEdge 1) q11EdgeS001G028082Y = q11EdgeS001G028082P01 := by
  rw [q11EdgeS001G028082P01U_exact]
  exact q11EdgeS001G028082P01AtU_exact

end Li2Lean.P0.Q11Data
end
