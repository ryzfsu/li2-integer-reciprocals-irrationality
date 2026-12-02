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
def q11EdgeS001G028082P05U : Rat := ((3821412234959561044853 : Rat) / 2506913543738235422500)
def q11EdgeS001G028082P05LogArgument : Rat := ((14693829756292828336893536262003381077791609 : Rat) / 6284615515778197606720145374033753506250000)
def q11EdgeS001G028082P05AtanArgument : Rat := ((3821412234959561044853 : Rat) / 301061931825000000000)
theorem q11EdgeS001G028082P05U_exact : q11EdgeS001G028082X - pinnedEdge 5 = q11EdgeS001G028082P05U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (28 : Int) * 5013827087476470845000) * (2506913543738235422500 : Int) = (3821412234959561044853 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 5) = N3.frac (3821412234959561044853) (2506913543738235422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P05U = N3.frac (3821412234959561044853) (2506913543738235422500) := rfl
  have hInt9 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821412234959561044853 : Int) * 2506913543738235422500 = (3821412234959561044853 : Int) * 2506913543738235422500 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 5) = q11EdgeS001G028082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P05LogArgument_exact : q11EdgeS001G028082P05U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P05LogArgument := by
  have hBridge1 : q11EdgeS001G028082P05U = N3.frac (3821412234959561044853) (2506913543738235422500) := rfl
  have hInt2 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821412234959561044853 : Int) * (3821412234959561044853 : Int) * (6284615515778197606720145374033753506250000 : Int) = (14603191469498627389062911262003381077791609 : Int) * 2506913543738235422500 * 2506913543738235422500 := rfl
  have hBridge6 : (q11EdgeS001G028082P05U * q11EdgeS001G028082P05U) = N3.frac (14603191469498627389062911262003381077791609) (6284615515778197606720145374033753506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05U ^ 2) = (q11EdgeS001G028082P05U * q11EdgeS001G028082P05U) := pow_two q11EdgeS001G028082P05U
  have hBridge8 : (q11EdgeS001G028082P05U ^ 2) = N3.frac (14603191469498627389062911262003381077791609) (6284615515778197606720145374033753506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14603191469498627389062911262003381077791609 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 6284615515778197606720145374033753506250000) * (6284615515778197606720145374033753506250000 : Int) = (14693829756292828336893536262003381077791609 : Int) * 6284615515778197606720145374033753506250000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P05U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (14693829756292828336893536262003381077791609) (6284615515778197606720145374033753506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P05LogArgument = N3.frac (14693829756292828336893536262003381077791609) (6284615515778197606720145374033753506250000) := rfl
  have hInt23 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14693829756292828336893536262003381077791609 : Int) * 6284615515778197606720145374033753506250000 = (14693829756292828336893536262003381077791609 : Int) * 6284615515778197606720145374033753506250000 := rfl
  have hBridge26 : ((q11EdgeS001G028082P05U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P05AtanArgument_exact : q11EdgeS001G028082P05U / q11EdgeS001G028082Y = q11EdgeS001G028082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P05U = N3.frac (3821412234959561044853) (2506913543738235422500) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3821412234959561044853 : Int) * 1002765417495294169 * (301061931825000000000 : Int) = (3821412234959561044853 : Int) * 2506913543738235422500 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P05U / q11EdgeS001G028082Y) = N3.frac (3821412234959561044853) (301061931825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P05AtanArgument = N3.frac (3821412234959561044853) (301061931825000000000) := rfl
  have hInt10 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3821412234959561044853 : Int) * 301061931825000000000 = (3821412234959561044853 : Int) * 301061931825000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P05U / q11EdgeS001G028082Y) = q11EdgeS001G028082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P05LogK : Int := 1
def q11EdgeS001G028082P05LogDown : Rat := ((1285363968013 : Rat) / 1099511627776)
def q11EdgeS001G028082P05LogUp : Rat := ((642681984007 : Rat) / 549755813888)
def q11EdgeS001G028082P05LogY : Rat := ((185852340237 : Rat) / 2384875595789)
theorem q11EdgeS001G028082P05LogK_exact : logRed q11EdgeS001G028082P05LogArgument = q11EdgeS001G028082P05LogK := by
  have hBridge1 : q11EdgeS001G028082P05LogArgument = N3.frac (14693829756292828336893536262003381077791609) (6284615515778197606720145374033753506250000) := rfl
  have hInt2 : (6284615515778197606720145374033753506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (871295925746401105782835514783967804525289 : Int) * 14693829756292828336893536262003381077791609 + (-2037145147245157086879295823627500771614354 : Int) * 6284615515778197606720145374033753506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P05LogArgument.num = (14693829756292828336893536262003381077791609 : Int) ∧ q11EdgeS001G028082P05LogArgument.den = (6284615515778197606720145374033753506250000 : Nat) := N3.canonical hInt2 (871295925746401105782835514783967804525289) (-2037145147245157086879295823627500771614354) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14693829756292828336893536262003381077791609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14693829756292828336893536262003381077791609 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14693829756292828336893536262003381077791609 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6284615515778197606720145374033753506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6284615515778197606720145374033753506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6284615515778197606720145374033753506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12569231031556395213440290748067507012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14693829756292828336893536262003381077791609 : Int) * 1 * (12569231031556395213440290748067507012500000 : Int) = (14693829756292828336893536262003381077791609 : Int) * 6284615515778197606720145374033753506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P05LogArgument / pow2z (1 : Int)) = N3.frac (14693829756292828336893536262003381077791609) (12569231031556395213440290748067507012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12569231031556395213440290748067507012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12569231031556395213440290748067507012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14693829756292828336893536262003381077791609 : Int) * 3 ≤ (4 : Int) * 12569231031556395213440290748067507012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6195434857347095843080554206259884816625173 rfl
  have hBridge42 : (q11EdgeS001G028082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12569231031556395213440290748067507012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12569231031556395213440290748067507012499999 rfl
  have hInt45 : (2 : Int) * 12569231031556395213440290748067507012500000 ≤ (14693829756292828336893536262003381077791609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18943027205765694583800027289875129208374827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G028082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14693829756292828336893536262003381077791609 : Int) - (Nat.log2 6284615515778197606720145374033753506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G028082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G028082P05LogDown_exact : rdn (q11EdgeS001G028082P05LogArgument / pow2z q11EdgeS001G028082P05LogK) = q11EdgeS001G028082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogArgument = N3.frac (14693829756292828336893536262003381077791609) (6284615515778197606720145374033753506250000) := rfl
  have hInt10 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12569231031556395213440290748067507012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14693829756292828336893536262003381077791609 : Int) * 1 * (12569231031556395213440290748067507012500000 : Int) = (14693829756292828336893536262003381077791609 : Int) * 6284615515778197606720145374033753506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P05LogArgument / pow2z q11EdgeS001G028082P05LogK) = N3.frac (14693829756292828336893536262003381077791609) (12569231031556395213440290748067507012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12569231031556395213440290748067507012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285363968013 : Int) * 12569231031556395213440290748067507012500000 ≤ (14693829756292828336893536262003381077791609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11491693278698785863757022478586103741631584 rfl
  have hInt18 : (14693829756292828336893536262003381077791609 : Int) * 1099511627776 < ((1285363968013 : Int)+1) * 12569231031556395213440290748067507012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1077537752857609349683268269481403270868415 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P05LogArgument / pow2z q11EdgeS001G028082P05LogK)) = N3.frac (1285363968013) 1099511627776 := root129_rdn_cert (1285363968013 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P05LogDown = N3.frac (1285363968013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285363968013 : Int) * 1099511627776 = (1285363968013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P05LogArgument / pow2z q11EdgeS001G028082P05LogK)) = q11EdgeS001G028082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P05LogUp_exact : rup (q11EdgeS001G028082P05LogArgument / pow2z q11EdgeS001G028082P05LogK) = q11EdgeS001G028082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogArgument = N3.frac (14693829756292828336893536262003381077791609) (6284615515778197606720145374033753506250000) := rfl
  have hInt10 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12569231031556395213440290748067507012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14693829756292828336893536262003381077791609 : Int) * 1 * (12569231031556395213440290748067507012500000 : Int) = (14693829756292828336893536262003381077791609 : Int) * 6284615515778197606720145374033753506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P05LogArgument / pow2z q11EdgeS001G028082P05LogK) = N3.frac (14693829756292828336893536262003381077791609) (12569231031556395213440290748067507012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12569231031556395213440290748067507012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285363968014 : Int)-1) * 12569231031556395213440290748067507012500000 < (14693829756292828336893536262003381077791609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11491693278698785863757022478586103741631583 rfl
  have hInt18 : (14693829756292828336893536262003381077791609 : Int) * 1099511627776 ≤ (1285363968014 : Int) * 12569231031556395213440290748067507012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1077537752857609349683268269481403270868416 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P05LogArgument / pow2z q11EdgeS001G028082P05LogK)) = N3.frac (1285363968014) 1099511627776 := root129_rup_cert (1285363968014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P05LogUp = N3.frac (642681984007) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285363968014 : Int) * 549755813888 = (642681984007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P05LogArgument / pow2z q11EdgeS001G028082P05LogK)) = q11EdgeS001G028082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P05LogY_exact : logCoordinate q11EdgeS001G028082P05LogDown = q11EdgeS001G028082P05LogY := by
  have hBridge1 : q11EdgeS001G028082P05LogDown = N3.frac (1285363968013) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1285363968013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (185852340237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P05LogDown - (1 : Rat)) = N3.frac (185852340237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1285363968013 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2384875595789 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P05LogDown + (1 : Rat)) = N3.frac (2384875595789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185852340237 : Int) * 1099511627776 * (2384875595789 : Int) = (185852340237 : Int) * 1099511627776 * (2384875595789 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P05LogDown - (1 : Rat)) / (q11EdgeS001G028082P05LogDown + (1 : Rat))) = N3.frac (185852340237) (2384875595789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P05LogDown = ((q11EdgeS001G028082P05LogDown - (1 : Rat)) / (q11EdgeS001G028082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P05LogDown = N3.frac (185852340237) (2384875595789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt23 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185852340237 : Int) * 2384875595789 = (185852340237 : Int) * 2384875595789 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P05LogDown = q11EdgeS001G028082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P05LogH0 : Rat := ((2296146038262818198240079748421231917580793779255762990089742940335035559914010182118009885797135989026058381630433857325325932 : Rat) / 2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385)
def q11EdgeS001G028082P05LogH1 : Rat := ((404364525733245004154255547288141075043412045045161935405078837757152964713118834045576398924038263489 : Rat) / 1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555)
def q11EdgeS001G028082P05LogH2 : Rat := ((14228982498359822947274630327907870848195905324380394249773044869500143749472 : Rat) / 70836175713856396010814267228484394175435368546386125559033479114995673852985)
def q11EdgeS001G028082P05LogH3 : Rat := ((357529836777063310215591180813984779545231713799975 : Rat) / 2490884804206340587354930448458195167608972629388957)
def q11EdgeS001G028082P05LogH4 : Rat := ((62874817512633441342803252 : Rat) / 563075529131603833738719579)
def q11EdgeS001G028082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P05LogP1 : Rat := ((34541092371569609216169 : Rat) / 5687631607389937714532521)
def q11EdgeS001G028082P05LogP2 : Rat := ((1193087062221304250743457126152542662571036561 : Rat) / 32349153301381046589025070759197339839077566615441)
def q11EdgeS001G028082P05LogP3 : Rat := ((41210530423510687955357950064592024393517465379472596520793051354809 : Rat) / 183990066789237392235881213580478945910221736484119806646840205493495256761)
def q11EdgeS001G028082P05LogP4 : Rat := ((1423456738039862320704220728125723922206486931209717934747538988868228490554613517998706721 : Rat) / 1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481)
def q11EdgeS001G028082P05LogP5 : Rat := ((49167750675568047976372281481736516167216339282132919310823604435188548211731804992331007334673500399904522171849 : Rat) / 5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601)
def q11EdgeS001G028082P05LogP6 : Rat := ((1698307817787100001971137736171316556302504627947621890968193077198122883582966203027273891046165114583105102336778967780724390407426481 : Rat) / 33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121)
theorem q11EdgeS001G028082P05LogH6_exact : hsum (q11EdgeS001G028082P05LogY ^ 2) 6 0 = q11EdgeS001G028082P05LogH6 := by
  have hBridge1 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt2 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge6 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge8 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P05LogH5_exact : hsum (q11EdgeS001G028082P05LogY ^ 2) 5 1 = q11EdgeS001G028082P05LogH5 := by
  have hBridge1 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt2 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge6 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge8 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34541092371569609216169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5687631607389937714532521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH6)) = q11EdgeS001G028082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 5 0 q11EdgeS001G028082P05LogH6 q11EdgeS001G028082P05LogH5 q11EdgeS001G028082P05LogH6_exact hBridge32
theorem q11EdgeS001G028082P05LogH4_exact : hsum (q11EdgeS001G028082P05LogY ^ 2) 4 2 = q11EdgeS001G028082P05LogH4 := by
  have hBridge1 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt2 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge6 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge8 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogH4 = N3.frac (62874817512633441342803252) (563075529131603833738719579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62563947681289314859857731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34541092371569609216169 : Int) * (1 : Int) * (62563947681289314859857731 : Int) = (34541092371569609216169 : Int) * 5687631607389937714532521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH5) = N3.frac (34541092371569609216169) (62563947681289314859857731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62563947681289314859857731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563075529131603833738719579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62563947681289314859857731 + (34541092371569609216169 : Int) * 9) * (563075529131603833738719579 : Int) = (62874817512633441342803252 : Int) * 9 * 62563947681289314859857731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH5)) = N3.frac (62874817512633441342803252) (563075529131603833738719579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563075529131603833738719579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563075529131603833738719579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62874817512633441342803252 : Int) * 563075529131603833738719579 = (62874817512633441342803252 : Int) * 563075529131603833738719579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH5)) = q11EdgeS001G028082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 4 1 q11EdgeS001G028082P05LogH5 q11EdgeS001G028082P05LogH4 q11EdgeS001G028082P05LogH5_exact hBridge32
theorem q11EdgeS001G028082P05LogH3_exact : hsum (q11EdgeS001G028082P05LogY ^ 2) 3 3 = q11EdgeS001G028082P05LogH3 := by
  have hBridge1 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt2 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge6 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge8 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogH3 = N3.frac (357529836777063310215591180813984779545231713799975) (2490884804206340587354930448458195167608972629388957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P05LogH4 = N3.frac (62874817512633441342803252) (563075529131603833738719579) := rfl
  have hInt19 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563075529131603833738719579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355840686315191512479275778351170738229853232769851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34541092371569609216169 : Int) * (62874817512633441342803252 : Int) * (355840686315191512479275778351170738229853232769851 : Int) = (241307208838828248045057494687720187911211575732 : Int) * 5687631607389937714532521 * 563075529131603833738719579 := rfl
  have hBridge23 : ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH4) = N3.frac (241307208838828248045057494687720187911211575732) (355840686315191512479275778351170738229853232769851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355840686315191512479275778351170738229853232769851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2490884804206340587354930448458195167608972629388957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355840686315191512479275778351170738229853232769851 + (241307208838828248045057494687720187911211575732 : Int) * 7) * (2490884804206340587354930448458195167608972629388957 : Int) = (357529836777063310215591180813984779545231713799975 : Int) * 7 * 355840686315191512479275778351170738229853232769851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH4)) = N3.frac (357529836777063310215591180813984779545231713799975) (2490884804206340587354930448458195167608972629388957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2490884804206340587354930448458195167608972629388957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2490884804206340587354930448458195167608972629388957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (357529836777063310215591180813984779545231713799975 : Int) * 2490884804206340587354930448458195167608972629388957 = (357529836777063310215591180813984779545231713799975 : Int) * 2490884804206340587354930448458195167608972629388957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH4)) = q11EdgeS001G028082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 3 2 q11EdgeS001G028082P05LogH4 q11EdgeS001G028082P05LogH3 q11EdgeS001G028082P05LogH4_exact hBridge32
theorem q11EdgeS001G028082P05LogH2_exact : hsum (q11EdgeS001G028082P05LogY ^ 2) 2 4 = q11EdgeS001G028082P05LogH2 := by
  have hBridge1 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt2 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge6 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge8 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogH2 = N3.frac (14228982498359822947274630327907870848195905324380394249773044869500143749472) (70836175713856396010814267228484394175435368546386125559033479114995673852985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P05LogH3 = N3.frac (357529836777063310215591180813984779545231713799975) (2490884804206340587354930448458195167608972629388957) := rfl
  have hInt19 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2490884804206340587354930448458195167608972629388957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14167235142771279202162853445696878835087073709277225111806695822999134770597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34541092371569609216169 : Int) * (357529836777063310215591180813984779545231713799975 : Int) * (14167235142771279202162853445696878835087073709277225111806695822999134770597 : Int) = (12349471117708749022355376442198402621766323020633827593269809300201795775 : Int) * 5687631607389937714532521 * 2490884804206340587354930448458195167608972629388957 := rfl
  have hBridge23 : ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH3) = N3.frac (12349471117708749022355376442198402621766323020633827593269809300201795775) (14167235142771279202162853445696878835087073709277225111806695822999134770597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14167235142771279202162853445696878835087073709277225111806695822999134770597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70836175713856396010814267228484394175435368546386125559033479114995673852985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14167235142771279202162853445696878835087073709277225111806695822999134770597 + (12349471117708749022355376442198402621766323020633827593269809300201795775 : Int) * 5) * (70836175713856396010814267228484394175435368546386125559033479114995673852985 : Int) = (14228982498359822947274630327907870848195905324380394249773044869500143749472 : Int) * 5 * 14167235142771279202162853445696878835087073709277225111806695822999134770597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH3)) = N3.frac (14228982498359822947274630327907870848195905324380394249773044869500143749472) (70836175713856396010814267228484394175435368546386125559033479114995673852985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70836175713856396010814267228484394175435368546386125559033479114995673852985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70836175713856396010814267228484394175435368546386125559033479114995673852985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14228982498359822947274630327907870848195905324380394249773044869500143749472 : Int) * 70836175713856396010814267228484394175435368546386125559033479114995673852985 = (14228982498359822947274630327907870848195905324380394249773044869500143749472 : Int) * 70836175713856396010814267228484394175435368546386125559033479114995673852985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH3)) = q11EdgeS001G028082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 2 3 q11EdgeS001G028082P05LogH3 q11EdgeS001G028082P05LogH2 q11EdgeS001G028082P05LogH3_exact hBridge32
theorem q11EdgeS001G028082P05LogH1_exact : hsum (q11EdgeS001G028082P05LogY ^ 2) 1 5 = q11EdgeS001G028082P05LogH1 := by
  have hBridge1 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt2 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge6 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge8 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogH1 = N3.frac (404364525733245004154255547288141075043412045045161935405078837757152964713118834045576398924038263489) (1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P05LogH2 = N3.frac (14228982498359822947274630327907870848195905324380394249773044869500143749472) (70836175713856396010814267228484394175435368546386125559033479114995673852985) := rfl
  have hInt19 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70836175713856396010814267228484394175435368546386125559033479114995673852985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402890071936757122274301172407326287520188049878343293992251686841120355138891180810814154212155425185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34541092371569609216169 : Int) * (14228982498359822947274630327907870848195905324380394249773044869500143749472 : Int) * (402890071936757122274301172407326287520188049878343293992251686841120355138891180810814154212155425185 : Int) = (491484598829293959984791626938262507741331722272880470942383638677536524742551078254081570627612768 : Int) * 5687631607389937714532521 * 70836175713856396010814267228484394175435368546386125559033479114995673852985 := rfl
  have hBridge23 : ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH2) = N3.frac (491484598829293959984791626938262507741331722272880470942383638677536524742551078254081570627612768) (402890071936757122274301172407326287520188049878343293992251686841120355138891180810814154212155425185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402890071936757122274301172407326287520188049878343293992251686841120355138891180810814154212155425185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 402890071936757122274301172407326287520188049878343293992251686841120355138891180810814154212155425185 + (491484598829293959984791626938262507741331722272880470942383638677536524742551078254081570627612768 : Int) * 3) * (1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555 : Int) = (404364525733245004154255547288141075043412045045161935405078837757152964713118834045576398924038263489 : Int) * 3 * 402890071936757122274301172407326287520188049878343293992251686841120355138891180810814154212155425185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH2)) = N3.frac (404364525733245004154255547288141075043412045045161935405078837757152964713118834045576398924038263489) (1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (404364525733245004154255547288141075043412045045161935405078837757152964713118834045576398924038263489 : Int) * 1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555 = (404364525733245004154255547288141075043412045045161935405078837757152964713118834045576398924038263489 : Int) * 1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH2)) = q11EdgeS001G028082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 1 4 q11EdgeS001G028082P05LogH2 q11EdgeS001G028082P05LogH1 q11EdgeS001G028082P05LogH2_exact hBridge32
theorem q11EdgeS001G028082P05LogH0_exact : hsum (q11EdgeS001G028082P05LogY ^ 2) 0 6 = q11EdgeS001G028082P05LogH0 := by
  have hBridge1 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt2 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge6 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge8 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P05LogH0 = N3.frac (2296146038262818198240079748421231917580793779255762990089742940335035559914010182118009885797135989026058381630433857325325932) (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P05LogH1 = N3.frac (404364525733245004154255547288141075043412045045161935405078837757152964713118834045576398924038263489) (1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555) := rfl
  have hInt19 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34541092371569609216169 : Int) * (404364525733245004154255547288141075043412045045161935405078837757152964713118834045576398924038263489 : Int) * (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 : Int) = (4655730811712650651538627569473326692336752144754507406701810482579634995469614194823782718061600878441637610885711060384547 : Int) * 5687631607389937714532521 * 1208670215810271366822903517221978862560564149635029881976755060523361065416673542432442462636466275555 := rfl
  have hBridge23 : ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH1) = N3.frac (4655730811712650651538627569473326692336752144754507406701810482579634995469614194823782718061600878441637610885711060384547) (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 + (4655730811712650651538627569473326692336752144754507406701810482579634995469614194823782718061600878441637610885711060384547 : Int) * 1) * (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 : Int) = (2296146038262818198240079748421231917580793779255762990089742940335035559914010182118009885797135989026058381630433857325325932 : Int) * 1 * 2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH1)) = N3.frac (2296146038262818198240079748421231917580793779255762990089742940335035559914010182118009885797135989026058381630433857325325932) (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2296146038262818198240079748421231917580793779255762990089742940335035559914010182118009885797135989026058381630433857325325932 : Int) * 2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 = (2296146038262818198240079748421231917580793779255762990089742940335035559914010182118009885797135989026058381630433857325325932 : Int) * 2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P05LogY ^ 2) * q11EdgeS001G028082P05LogH1)) = q11EdgeS001G028082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 0 5 q11EdgeS001G028082P05LogH1 q11EdgeS001G028082P05LogH0 q11EdgeS001G028082P05LogH1_exact hBridge32
theorem q11EdgeS001G028082P05LogP0_exact : (q11EdgeS001G028082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P05LogP0 := by
  have hBridge1 : q11EdgeS001G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P05LogP1_exact : (q11EdgeS001G028082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P05LogP1 := by
  have hBridge1 : q11EdgeS001G028082P05LogP1 = N3.frac (34541092371569609216169) (5687631607389937714532521) := rfl
  have hBridge2 : q11EdgeS001G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt4 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge8 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge10 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34541092371569609216169 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 1 * 5687631607389937714532521 := rfl
  have hBridge15 : (q11EdgeS001G028082P05LogP0 * (q11EdgeS001G028082P05LogY ^ 2)) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34541092371569609216169 : Int) * 5687631607389937714532521 = (34541092371569609216169 : Int) * 5687631607389937714532521 := rfl
  have hBridge19 : (q11EdgeS001G028082P05LogP0 * (q11EdgeS001G028082P05LogY ^ 2)) = q11EdgeS001G028082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 0 q11EdgeS001G028082P05LogP0 q11EdgeS001G028082P05LogP1 q11EdgeS001G028082P05LogP0_exact hBridge19
theorem q11EdgeS001G028082P05LogP2_exact : (q11EdgeS001G028082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P05LogP2 := by
  have hBridge1 : q11EdgeS001G028082P05LogP2 = N3.frac (1193087062221304250743457126152542662571036561) (32349153301381046589025070759197339839077566615441) := rfl
  have hBridge2 : q11EdgeS001G028082P05LogP1 = N3.frac (34541092371569609216169) (5687631607389937714532521) := rfl
  have hBridge3 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt4 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge8 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge10 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge9.trans hBridge8
  have hInt11 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32349153301381046589025070759197339839077566615441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34541092371569609216169 : Int) * (34541092371569609216169 : Int) * (32349153301381046589025070759197339839077566615441 : Int) = (1193087062221304250743457126152542662571036561 : Int) * 5687631607389937714532521 * 5687631607389937714532521 := rfl
  have hBridge15 : (q11EdgeS001G028082P05LogP1 * (q11EdgeS001G028082P05LogY ^ 2)) = N3.frac (1193087062221304250743457126152542662571036561) (32349153301381046589025070759197339839077566615441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32349153301381046589025070759197339839077566615441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32349153301381046589025070759197339839077566615441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1193087062221304250743457126152542662571036561 : Int) * 32349153301381046589025070759197339839077566615441 = (1193087062221304250743457126152542662571036561 : Int) * 32349153301381046589025070759197339839077566615441 := rfl
  have hBridge19 : (q11EdgeS001G028082P05LogP1 * (q11EdgeS001G028082P05LogY ^ 2)) = q11EdgeS001G028082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 1 q11EdgeS001G028082P05LogP1 q11EdgeS001G028082P05LogP2 q11EdgeS001G028082P05LogP1_exact hBridge19
theorem q11EdgeS001G028082P05LogP3_exact : (q11EdgeS001G028082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P05LogP3 := by
  have hBridge1 : q11EdgeS001G028082P05LogP3 = N3.frac (41210530423510687955357950064592024393517465379472596520793051354809) (183990066789237392235881213580478945910221736484119806646840205493495256761) := rfl
  have hBridge2 : q11EdgeS001G028082P05LogP2 = N3.frac (1193087062221304250743457126152542662571036561) (32349153301381046589025070759197339839077566615441) := rfl
  have hBridge3 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt4 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge8 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge10 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge9.trans hBridge8
  have hInt11 : (32349153301381046589025070759197339839077566615441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183990066789237392235881213580478945910221736484119806646840205493495256761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193087062221304250743457126152542662571036561 : Int) * (34541092371569609216169 : Int) * (183990066789237392235881213580478945910221736484119806646840205493495256761 : Int) = (41210530423510687955357950064592024393517465379472596520793051354809 : Int) * 32349153301381046589025070759197339839077566615441 * 5687631607389937714532521 := rfl
  have hBridge15 : (q11EdgeS001G028082P05LogP2 * (q11EdgeS001G028082P05LogY ^ 2)) = N3.frac (41210530423510687955357950064592024393517465379472596520793051354809) (183990066789237392235881213580478945910221736484119806646840205493495256761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183990066789237392235881213580478945910221736484119806646840205493495256761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183990066789237392235881213580478945910221736484119806646840205493495256761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41210530423510687955357950064592024393517465379472596520793051354809 : Int) * 183990066789237392235881213580478945910221736484119806646840205493495256761 = (41210530423510687955357950064592024393517465379472596520793051354809 : Int) * 183990066789237392235881213580478945910221736484119806646840205493495256761 := rfl
  have hBridge19 : (q11EdgeS001G028082P05LogP2 * (q11EdgeS001G028082P05LogY ^ 2)) = q11EdgeS001G028082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 2 q11EdgeS001G028082P05LogP2 q11EdgeS001G028082P05LogP3 q11EdgeS001G028082P05LogP2_exact hBridge19
theorem q11EdgeS001G028082P05LogP4_exact : (q11EdgeS001G028082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P05LogP4 := by
  have hBridge1 : q11EdgeS001G028082P05LogP4 = N3.frac (1423456738039862320704220728125723922206486931209717934747538988868228490554613517998706721) (1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481) := rfl
  have hBridge2 : q11EdgeS001G028082P05LogP3 = N3.frac (41210530423510687955357950064592024393517465379472596520793051354809) (183990066789237392235881213580478945910221736484119806646840205493495256761) := rfl
  have hBridge3 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt4 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge8 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge10 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge9.trans hBridge8
  have hInt11 : (183990066789237392235881213580478945910221736484119806646840205493495256761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41210530423510687955357950064592024393517465379472596520793051354809 : Int) * (34541092371569609216169 : Int) * (1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481 : Int) = (1423456738039862320704220728125723922206486931209717934747538988868228490554613517998706721 : Int) * 183990066789237392235881213580478945910221736484119806646840205493495256761 * 5687631607389937714532521 := rfl
  have hBridge15 : (q11EdgeS001G028082P05LogP3 * (q11EdgeS001G028082P05LogY ^ 2)) = N3.frac (1423456738039862320704220728125723922206486931209717934747538988868228490554613517998706721) (1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1423456738039862320704220728125723922206486931209717934747538988868228490554613517998706721 : Int) * 1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481 = (1423456738039862320704220728125723922206486931209717934747538988868228490554613517998706721 : Int) * 1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481 := rfl
  have hBridge19 : (q11EdgeS001G028082P05LogP3 * (q11EdgeS001G028082P05LogY ^ 2)) = q11EdgeS001G028082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 3 q11EdgeS001G028082P05LogP3 q11EdgeS001G028082P05LogP4 q11EdgeS001G028082P05LogP3_exact hBridge19
theorem q11EdgeS001G028082P05LogP5_exact : (q11EdgeS001G028082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P05LogP5 := by
  have hBridge1 : q11EdgeS001G028082P05LogP5 = N3.frac (49167750675568047976372281481736516167216339282132919310823604435188548211731804992331007334673500399904522171849) (5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601) := rfl
  have hBridge2 : q11EdgeS001G028082P05LogP4 = N3.frac (1423456738039862320704220728125723922206486931209717934747538988868228490554613517998706721) (1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481) := rfl
  have hBridge3 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt4 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge8 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge10 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge9.trans hBridge8
  have hInt11 : (1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1423456738039862320704220728125723922206486931209717934747538988868228490554613517998706721 : Int) * (34541092371569609216169 : Int) * (5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601 : Int) = (49167750675568047976372281481736516167216339282132919310823604435188548211731804992331007334673500399904522171849 : Int) * 1046467719316252265647535512746302045506981947735956607772082303483429493867249820287828971979624481 * 5687631607389937714532521 := rfl
  have hBridge15 : (q11EdgeS001G028082P05LogP4 * (q11EdgeS001G028082P05LogY ^ 2)) = N3.frac (49167750675568047976372281481736516167216339282132919310823604435188548211731804992331007334673500399904522171849) (5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49167750675568047976372281481736516167216339282132919310823604435188548211731804992331007334673500399904522171849 : Int) * 5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601 = (49167750675568047976372281481736516167216339282132919310823604435188548211731804992331007334673500399904522171849 : Int) * 5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601 := rfl
  have hBridge19 : (q11EdgeS001G028082P05LogP4 * (q11EdgeS001G028082P05LogY ^ 2)) = q11EdgeS001G028082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 4 q11EdgeS001G028082P05LogP4 q11EdgeS001G028082P05LogP5 q11EdgeS001G028082P05LogP4_exact hBridge19
theorem q11EdgeS001G028082P05LogP6_exact : (q11EdgeS001G028082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P05LogP6 := by
  have hBridge1 : q11EdgeS001G028082P05LogP6 = N3.frac (1698307817787100001971137736171316556302504627947621890968193077198122883582966203027273891046165114583105102336778967780724390407426481) (33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121) := rfl
  have hBridge2 : q11EdgeS001G028082P05LogP5 = N3.frac (49167750675568047976372281481736516167216339282132919310823604435188548211731804992331007334673500399904522171849) (5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601) := rfl
  have hBridge3 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hInt4 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge8 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge10 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge9.trans hBridge8
  have hInt11 : (5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49167750675568047976372281481736516167216339282132919310823604435188548211731804992331007334673500399904522171849 : Int) * (34541092371569609216169 : Int) * (33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121 : Int) = (1698307817787100001971137736171316556302504627947621890968193077198122883582966203027273891046165114583105102336778967780724390407426481 : Int) * 5951922876496378045684522391822749586723265005483138916059847090525859545242962514086197670335258151032770763687138042246601 * 5687631607389937714532521 := rfl
  have hBridge15 : (q11EdgeS001G028082P05LogP5 * (q11EdgeS001G028082P05LogY ^ 2)) = N3.frac (1698307817787100001971137736171316556302504627947621890968193077198122883582966203027273891046165114583105102336778967780724390407426481) (33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1698307817787100001971137736171316556302504627947621890968193077198122883582966203027273891046165114583105102336778967780724390407426481 : Int) * 33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121 = (1698307817787100001971137736171316556302504627947621890968193077198122883582966203027273891046165114583105102336778967780724390407426481 : Int) * 33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121 := rfl
  have hBridge19 : (q11EdgeS001G028082P05LogP5 * (q11EdgeS001G028082P05LogY ^ 2)) = q11EdgeS001G028082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05LogY ^ 2) 5 q11EdgeS001G028082P05LogP5 q11EdgeS001G028082P05LogP6 q11EdgeS001G028082P05LogP5_exact hBridge19
def q11EdgeS001G028082P05LogPositive : QI := ⟨((933840509753 : Rat) / 1099511627776), ((933840509755 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P05LogPositive_exact : logPos q11EdgeS001G028082P05LogArgument q11EdgeS001G028082P05LogK = q11EdgeS001G028082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P05LogArgument q11EdgeS001G028082P05LogK q11EdgeS001G028082P05LogDown q11EdgeS001G028082P05LogUp q11EdgeS001G028082P05LogY q11EdgeS001G028082P05LogH0 q11EdgeS001G028082P05LogP6 q11EdgeS001G028082P05LogPositive
    q11EdgeS001G028082P05LogDown_exact q11EdgeS001G028082P05LogUp_exact q11EdgeS001G028082P05LogY_exact q11EdgeS001G028082P05LogH0_exact q11EdgeS001G028082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P05LogDown = N3.frac (1285363968013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P05LogUp = N3.frac (642681984007) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082P05LogY = N3.frac (185852340237) (2384875595789) := rfl
  have hBridge7 : q11EdgeS001G028082P05LogH0 = N3.frac (2296146038262818198240079748421231917580793779255762990089742940335035559914010182118009885797135989026058381630433857325325932) (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385) := rfl
  have hBridge8 : q11EdgeS001G028082P05LogP6 = N3.frac (1698307817787100001971137736171316556302504627947621890968193077198122883582966203027273891046165114583105102336778967780724390407426481) (33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1285363968013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285363968012 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2384875595789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384875595788 rfl
  have hInt15 : (0 : Int) * 2384875595789 ≤ (185852340237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185852340237 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G028082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185852340237 : Int) * (2296146038262818198240079748421231917580793779255762990089742940335035559914010182118009885797135989026058381630433857325325932 : Int) * (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 : Int) = (426744114737060908205790616013596157940909627398775135877191364111015819652632418830078706580498831792628500601804984045550789910983125884 : Int) * 2384875595789 * 2291490307451105547588541120851758590888457027111008482683041129852455924918540567923186103079074388147616744019548146264941385 := rfl
  have hBridge21 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0) = N3.frac (426744114737060908205790616013596157940909627398775135877191364111015819652632418830078706580498831792628500601804984045550789910983125884) (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (426744114737060908205790616013596157940909627398775135877191364111015819652632418830078706580498831792628500601804984045550789910983125884 : Int) * (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 : Int) = (853488229474121816411581232027192315881819254797550271754382728222031639305264837660157413160997663585257001203609968091101579821966251768 : Int) * 1 * 5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) = N3.frac (853488229474121816411581232027192315881819254797550271754382728222031639305264837660157413160997663585257001203609968091101579821966251768) (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80733630680672611132270796080262630840256633473039476294298061858197514168339834749166497270003969711149821246478196232608975202544818985041259423632934982569469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185852340237 : Int) * (1698307817787100001971137736171316556302504627947621890968193077198122883582966203027273891046165114583105102336778967780724390407426481 : Int) * (80733630680672611132270796080262630840256633473039476294298061858197514168339834749166497270003969711149821246478196232608975202544818985041259423632934982569469 : Int) = (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997 : Int) * 2384875595789 * 33852344677108036397191005412959046851008572423080086344079458674119570280754830650883882220471372905804718934950681564978188075163320455605316211121 := rfl
  have hBridge31 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) = N3.frac (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997) (80733630680672611132270796080262630840256633473039476294298061858197514168339834749166497270003969711149821246478196232608975202544818985041259423632934982569469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2384875595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (185852340237 : Int) * (185852340237 : Int) * (5687631607389937714532521 : Int) = (34541092371569609216169 : Int) * 2384875595789 * 2384875595789 := rfl
  have hBridge36 : (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) = N3.frac (34541092371569609216169) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G028082P05LogY ^ 2) = (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogY) := pow_two q11EdgeS001G028082P05LogY
  have hBridge38 : (q11EdgeS001G028082P05LogY ^ 2) = N3.frac (34541092371569609216169) (5687631607389937714532521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5687631607389937714532521 - (34541092371569609216169 : Int) * 1) * (5687631607389937714532521 : Int) = (5653090515018368105316352 : Int) * 1 * 5687631607389937714532521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2)) = N3.frac (5653090515018368105316352) (5687631607389937714532521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80733630680672611132270796080262630840256633473039476294298061858197514168339834749166497270003969711149821246478196232608975202544818985041259423632934982569469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5687631607389937714532521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80243333842317251444673994580268482195546269395229507494640631842388285795158332634331764799893514048567523583690058176230316962031202116504362443682599590166528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5653090515018368105316352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997 : Int) * 5687631607389937714532521 * (80243333842317251444673994580268482195546269395229507494640631842388285795158332634331764799893514048567523583690058176230316962031202116504362443682599590166528 : Int) = (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997 : Int) * 80733630680672611132270796080262630840256633473039476294298061858197514168339834749166497270003969711149821246478196232608975202544818985041259423632934982569469 * (5653090515018368105316352 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))) = N3.frac (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997) (80243333842317251444673994580268482195546269395229507494640631842388285795158332634331764799893514048567523583690058176230316962031202116504362443682599590166528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80243333842317251444673994580268482195546269395229507494640631842388285795158332634331764799893514048567523583690058176230316962031202116504362443682599590166528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997 : Int) * (40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264 : Int) = (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997 : Int) * 1 * 80243333842317251444673994580268482195546269395229507494640631842388285795158332634331764799893514048567523583690058176230316962031202116504362443682599590166528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2)))) = N3.frac (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997) (40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G028082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G028082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G028082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G028082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((642681984007 : Int) * 1099511627776 - (1285363968013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G028082P05LogUp - q11EdgeS001G028082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285363968013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1285363968013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1285363968013 : Int) = (1 : Int) * 1099511627776 * (1285363968013 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G028082P05LogUp - q11EdgeS001G028082P05LogDown) / q11EdgeS001G028082P05LogDown) = N3.frac (1) (1285363968013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((853488229474121816411581232027192315881819254797550271754382728222031639305264837660157413160997663585257001203609968091101579821966251768 : Int) * 40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264 - (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997 : Int) * 5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765) * (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) = (2412423107359867700722348603633737152516308026669446493594809619728696095733558048907899327412003125461219596132135264102079428042226335457254067162906489047496323 : Int) * 5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 * 40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) = N3.frac (2412423107359867700722348603633737152516308026669446493594809619728696095733558048907899327412003125461219596132135264102079428042226335457254067162906489047496323) (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G028082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2412423107359867700722348603633737152516308026669446493594809619728696095733558048907899327412003125461219596132135264102079428042226335457254067162906489047496323 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640) * (1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 : Int) = (1251159470088949397726647553374582048085623303870414099420628253835654593280630914734346758362907349800739099959339258984146692940391786644427994946582280273257479479199183270163 : Int) * 15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) + ((q11EdgeS001G028082P05LogK : Rat) * L2.lo)) = N3.frac (1251159470088949397726647553374582048085623303870414099420628253835654593280630914734346758362907349800739099959339258984146692940391786644427994946582280273257479479199183270163) (1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((853488229474121816411581232027192315881819254797550271754382728222031639305264837660157413160997663585257001203609968091101579821966251768 : Int) * 40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264 + (315634482378525109995883261196901466342164256808588522695249937128533540817396976382696926589298746749579339891425748478648850216325445398375615997 : Int) * 5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765) * (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) = (2412423107360110739273780067968433982627429640798529960072552232891171438185147019734328723083817802094693356167132440193795825868554895071920637755863238271814013 : Int) * 5464919312227174128791945097820663620593508059374290080579350603803267537604967488218174879967832698812198122474052187986172600595037827765 * 40121666921158625722336997290134241097773134697614753747320315921194142897579166317165882399946757024283761791845029088115158481015601058252181221841299795083264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) = N3.frac (2412423107360110739273780067968433982627429640798529960072552232891171438185147019734328723083817802094693356167132440193795825868554895071920637755863238271814013) (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285363968013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2412423107360110739273780067968433982627429640798529960072552232891171438185147019734328723083817802094693356167132440193795825868554895071920637755863238271814013 : Int) * 1285363968013 + (1 : Int) * 15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640) * (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) = (2412423107372128223931082865180931235073313683613744587515713833976255862160188498027808037274686449222895886457512118392527938127625797046841320052251618827815293 : Int) * 15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 * 1285363968013 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) + ((q11EdgeS001G028082P05LogUp - q11EdgeS001G028082P05LogDown) / q11EdgeS001G028082P05LogDown)) = N3.frac (2412423107372128223931082865180931235073313683613744587515713833976255862160188498027808037274686449222895886457512118392527938127625797046841320052251618827815293) (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G028082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2412423107372128223931082865180931235073313683613744587515713833976255862160188498027808037274686449222895886457512118392527938127625797046841320052251618827815293 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640) * (1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 : Int) = (1251159470090118652337107939966668854712906915253947555912436846737470145669713706134261352524727885726965253814601667788544062170210111476248634452401232470117417125150349463277 : Int) * 15446841764646070903099743956701682822642656858581680192718321629659745015567979032108864723979501454349248289860336198924336015191006407427089770408900421107056640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) + ((q11EdgeS001G028082P05LogUp - q11EdgeS001G028082P05LogDown) / q11EdgeS001G028082P05LogDown)) + ((q11EdgeS001G028082P05LogK : Rat) * L2.hi)) = N3.frac (1251159470090118652337107939966668854712906915253947555912436846737470145669713706134261352524727885726965253814601667788544062170210111476248634452401232470117417125150349463277) (1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933840509753 : Int) * 1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 ≤ (1251159470088949397726647553374582048085623303870414099420628253835654593280630914734346758362907349800739099959339258984146692940391786644427994946582280273257479479199183270163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910953279702639302227676266180605203968190441318580818044732515087540798591457600427785022377558748175141307438501533289257088983602043087413564669865809549210730306666902847488 rfl
  have hInt114 : (1251159470088949397726647553374582048085623303870414099420628253835654593280630914734346758362907349800739099959339258984146692940391786644427994946582280273257479479199183270163 : Int) * 1099511627776 < ((933840509753 : Int)+1) * 1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562172346350796109521185424026082992466083932554336375627287598825017281659089716324540486119631865986278397939109264490239677601843972025185786298390227314789269693333097152511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) + ((q11EdgeS001G028082P05LogK : Rat) * L2.lo))) = N3.frac (933840509753) 1099511627776 := root129_rdn_cert (933840509753 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933840509755 : Int)-1) * 1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 < (1251159470090118652337107939966668854712906915253947555912436846737470145669713706134261352524727885726965253814601667788544062170210111476248634452401232470117417125150349463277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723436693681096349110424651432265093050590257309804016072049754208008382090859497917183321709974408117110610206596164119402094986788812691102567621811009666839047102942205181951 rfl
  have hInt118 : (1251159470090118652337107939966668854712906915253947555912436846737470145669713706134261352524727885726965253814601667788544062170210111476248634452401232470117417125150349463277 : Int) * 1099511627776 ≤ (933840509755 : Int) * 1473125626053435411748861690206688196434274373872917193672020113912558080250547316752325508497190614161419705377610797779496766585446015112599350968256036864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749688932372339062638437038774423103383684116563113177599970359704549698159687818835142186787216206044309095171014633660094671598657202421496783346445027197160952897057794818048 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) + ((q11EdgeS001G028082P05LogUp - q11EdgeS001G028082P05LogDown) / q11EdgeS001G028082P05LogDown)) + ((q11EdgeS001G028082P05LogK : Rat) * L2.hi))) = N3.frac (933840509755) 1099511627776 := root129_rup_cert (933840509755 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G028082P05LogPositive.lo = N3.frac (933840509753) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G028082P05LogPositive.hi = N3.frac (933840509755) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933840509753 : Int) * 1099511627776 = (933840509753 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) + ((q11EdgeS001G028082P05LogK : Rat) * L2.lo))) = q11EdgeS001G028082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933840509755 : Int) * 1099511627776 = (933840509755 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P05LogY * q11EdgeS001G028082P05LogP6) / ((1 : Rat) - (q11EdgeS001G028082P05LogY ^ 2))))) + ((q11EdgeS001G028082P05LogUp - q11EdgeS001G028082P05LogDown) / q11EdgeS001G028082P05LogDown)) + ((q11EdgeS001G028082P05LogK : Rat) * L2.hi))) = q11EdgeS001G028082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G028082P05LogValue : QI := ⟨((933840509753 : Rat) / 1099511627776), ((933840509755 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P05LogValue_exact : logI q11EdgeS001G028082P05LogArgument = q11EdgeS001G028082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P05LogArgument q11EdgeS001G028082P05LogK q11EdgeS001G028082P05LogPositive q11EdgeS001G028082P05LogValue q11EdgeS001G028082P05LogK_exact q11EdgeS001G028082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P05LogArgument = N3.frac (14693829756292828336893536262003381077791609) (6284615515778197606720145374033753506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6284615515778197606720145374033753506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6284615515778197606720145374033753506249999 rfl
  have hInt7 : (0 : Int) * 6284615515778197606720145374033753506250000 < (14693829756292828336893536262003381077791609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14693829756292828336893536262003381077791608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P05LogPositive.lo = N3.frac (933840509753) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082P05LogPositive.hi = N3.frac (933840509755) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G028082P05LogValue.lo = N3.frac (933840509753) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082P05LogValue.hi = N3.frac (933840509755) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (933840509753 : Int) * 1099511627776 = (933840509753 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082P05LogPositive.lo = q11EdgeS001G028082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (933840509755 : Int) * 1099511627776 = (933840509755 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G028082P05LogPositive.hi = q11EdgeS001G028082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P05AtanMagnitude : Rat := ((3821412234959561044853 : Rat) / 301061931825000000000)
def q11EdgeS001G028082P05AtanReduced : Rat := ((301061931825000000000 : Rat) / 3821412234959561044853)
def q11EdgeS001G028082P05AtanRatio : Rat := ((301061931825000000000 : Rat) / 3821412234959561044853)
def q11EdgeS001G028082P05AtanDown : Rat := ((86622712853 : Rat) / 1099511627776)
def q11EdgeS001G028082P05AtanUp : Rat := ((43311356427 : Rat) / 549755813888)
def q11EdgeS001G028082P05AtanIndex : Nat := 0
theorem q11EdgeS001G028082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P05AtanArgument = q11EdgeS001G028082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P05AtanArgument = N3.frac (3821412234959561044853) (301061931825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (301061931825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301061931824999999999 rfl
  have hInt5 : (0 : Int) * 301061931825000000000 ≤ (3821412234959561044853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3821412234959561044853 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P05AtanMagnitude = N3.frac (3821412234959561044853) (301061931825000000000) := rfl
  have hInt8 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3821412234959561044853 : Int) * 301061931825000000000 = (3821412234959561044853 : Int) * 301061931825000000000 := rfl
  have hBridge11 : q11EdgeS001G028082P05AtanArgument = q11EdgeS001G028082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P05AtanMagnitude = q11EdgeS001G028082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P05AtanMagnitude = N3.frac (3821412234959561044853) (301061931825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (301061931825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301061931824999999999 rfl
  have hInt5 : (1 : Int) * 301061931825000000000 < (3821412234959561044853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3520350303134561044852 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (301061931825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 301061931825000000000 * (3821412234959561044853 : Int) = (301061931825000000000 : Int) * 1 * (3821412234959561044853 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P05AtanMagnitude) = N3.frac (301061931825000000000) (3821412234959561044853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P05AtanReduced = N3.frac (301061931825000000000) (3821412234959561044853) := rfl
  have hInt14 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (301061931825000000000 : Int) * 3821412234959561044853 = (301061931825000000000 : Int) * 3821412234959561044853 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P05AtanMagnitude) = q11EdgeS001G028082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P05AtanIndex_exact : atIdx q11EdgeS001G028082P05AtanReduced = q11EdgeS001G028082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P05AtanReduced = N3.frac (301061931825000000000) (3821412234959561044853) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3821412234959561044853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821412234959561044852 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (301061931825000000000 : Int) * 8 < (1 : Int) * 3821412234959561044853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412916780359561044852 rfl
  have hBridge13 : q11EdgeS001G028082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P05AtanIndex]
theorem q11EdgeS001G028082P05AtanRatio_exact : (q11EdgeS001G028082P05AtanReduced - (q11EdgeS001G028082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P05AtanReduced * ((q11EdgeS001G028082P05AtanIndex : Rat) / 4)) = q11EdgeS001G028082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P05AtanReduced = N3.frac (301061931825000000000) (3821412234959561044853) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((301061931825000000000 : Int) * 1 - (0 : Int) * 3821412234959561044853) * (3821412234959561044853 : Int) = (301061931825000000000 : Int) * 3821412234959561044853 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P05AtanReduced - ((q11EdgeS001G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (301061931825000000000) (3821412234959561044853) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301061931825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3821412234959561044853 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P05AtanReduced * ((q11EdgeS001G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P05AtanReduced * ((q11EdgeS001G028082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (301061931825000000000 : Int) * 1 * (3821412234959561044853 : Int) = (301061931825000000000 : Int) * 3821412234959561044853 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P05AtanReduced - ((q11EdgeS001G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P05AtanReduced * ((q11EdgeS001G028082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (301061931825000000000) (3821412234959561044853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P05AtanRatio = N3.frac (301061931825000000000) (3821412234959561044853) := rfl
  have hInt35 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3821412234959561044853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (301061931825000000000 : Int) * 3821412234959561044853 = (301061931825000000000 : Int) * 3821412234959561044853 := rfl
  have hBridge38 : ((q11EdgeS001G028082P05AtanReduced - ((q11EdgeS001G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P05AtanReduced * ((q11EdgeS001G028082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P05AtanDown_exact : rdn q11EdgeS001G028082P05AtanRatio = q11EdgeS001G028082P05AtanDown := by
  have hBridge1 : q11EdgeS001G028082P05AtanRatio = N3.frac (301061931825000000000) (3821412234959561044853) := rfl
  have hInt2 : 0 < (3821412234959561044853 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86622712853 : Int) * 3821412234959561044853 ≤ (301061931825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 449863915973927404391 rfl
  have hInt4 : (301061931825000000000 : Int) * 1099511627776 < ((86622712853 : Int)+1) * 3821412234959561044853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3371548318985633640461 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P05AtanRatio) = N3.frac (86622712853) 1099511627776 := root129_rdn_cert (86622712853 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86622712853 : Int) * 1099511627776 = (86622712853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P05AtanRatio) = q11EdgeS001G028082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P05AtanUp_exact : rup q11EdgeS001G028082P05AtanRatio = q11EdgeS001G028082P05AtanUp := by
  have hBridge1 : q11EdgeS001G028082P05AtanRatio = N3.frac (301061931825000000000) (3821412234959561044853) := rfl
  have hInt2 : 0 < (3821412234959561044853 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86622712854 : Int)-1) * 3821412234959561044853 < (301061931825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449863915973927404390 rfl
  have hInt4 : (301061931825000000000 : Int) * 1099511627776 ≤ (86622712854 : Int) * 3821412234959561044853 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3371548318985633640462 rfl
  have hBridge5 : (rup q11EdgeS001G028082P05AtanRatio) = N3.frac (86622712854) 1099511627776 := root129_rup_cert (86622712854 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P05AtanUp = N3.frac (43311356427) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86622712854 : Int) * 549755813888 = (43311356427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P05AtanRatio) = q11EdgeS001G028082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P05AtanH0 : Rat := ((8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G028082P05AtanH1 : Rat := ((2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G028082P05AtanH2 : Rat := ((1219022735200733019112389092241384971299463198145433692797340275430550209613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G028082P05AtanH3 : Rat := ((143993729205346978771304523377886869130754245026959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G028082P05AtanH4 : Rat := ((13230652566322801299171455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G028082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P05AtanP1 : Rat := ((7503494382013291399609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082P05AtanP2 : Rat := ((56302427940905025808590273654579566125352881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082P05AtanP3 : Rat := ((422464951748289027219041621442118814665676532197272446927510423529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082P05AtanP4 : Rat := ((3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082P05AtanP5 : Rat := ((23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082P05AtanP6 : Rat := ((178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082P05AtanH6_exact : hsum (-q11EdgeS001G028082P05AtanDown ^ 2) 6 0 = q11EdgeS001G028082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge8 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (-7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P05AtanH5_exact : hsum (-q11EdgeS001G028082P05AtanDown ^ 2) 5 1 = q11EdgeS001G028082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge8 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (-7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7503494382013291399609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH6)) = q11EdgeS001G028082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P05AtanDown ^ 2) 5 0 q11EdgeS001G028082P05AtanH6 q11EdgeS001G028082P05AtanH5 q11EdgeS001G028082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6f1cf1d0246db8c : q11EdgeS001G028082P05AtanH4 = N3.frac (13230652566322801299171455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanH4_exact : hsum (-q11EdgeS001G028082P05AtanDown ^ 2) 4 2 = q11EdgeS001G028082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge8 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (-7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P05AtanH4 = N3.frac (13230652566322801299171455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6f1cf1d0246db8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7503494382013291399609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7503494382013291399609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH5) = N3.frac (-7503494382013291399609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7503494382013291399609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13230652566322801299171455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH5)) = N3.frac (13230652566322801299171455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13230652566322801299171455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13230652566322801299171455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH5)) = q11EdgeS001G028082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P05AtanDown ^ 2) 4 1 q11EdgeS001G028082P05AtanH5 q11EdgeS001G028082P05AtanH4 q11EdgeS001G028082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0fdebc61c894a0b6 : q11EdgeS001G028082P05AtanH3 = N3.frac (143993729205346978771304523377886869130754245026959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanH3_exact : hsum (-q11EdgeS001G028082P05AtanDown ^ 2) 3 3 = q11EdgeS001G028082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge8 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (-7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P05AtanH3 = N3.frac (143993729205346978771304523377886869130754245026959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fdebc61c894a0b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P05AtanH4 = N3.frac (13230652566322801299171455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6f1cf1d0246db8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7503494382013291399609 : Int) * (13230652566322801299171455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-99276127201772875837182151575021402169010961095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH4) = N3.frac (-99276127201772875837182151575021402169010961095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-99276127201772875837182151575021402169010961095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143993729205346978771304523377886869130754245026959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH4)) = N3.frac (143993729205346978771304523377886869130754245026959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143993729205346978771304523377886869130754245026959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143993729205346978771304523377886869130754245026959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH4)) = q11EdgeS001G028082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P05AtanDown ^ 2) 3 2 q11EdgeS001G028082P05AtanH4 q11EdgeS001G028082P05AtanH3 q11EdgeS001G028082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bc7c9692c765c0a : q11EdgeS001G028082P05AtanH2 = N3.frac (1219022735200733019112389092241384971299463198145433692797340275430550209613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanH2_exact : hsum (-q11EdgeS001G028082P05AtanDown ^ 2) 2 4 = q11EdgeS001G028082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge8 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (-7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P05AtanH2 = N3.frac (1219022735200733019112389092241384971299463198145433692797340275430550209613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bc7c9692c765c0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P05AtanH3 = N3.frac (143993729205346978771304523377886869130754245026959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fdebc61c894a0b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7503494382013291399609 : Int) * (143993729205346978771304523377886869130754245026959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1080456138137464257767215154691512033796628477874049036186564413047059031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH3) = N3.frac (-1080456138137464257767215154691512033796628477874049036186564413047059031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1080456138137464257767215154691512033796628477874049036186564413047059031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219022735200733019112389092241384971299463198145433692797340275430550209613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH3)) = N3.frac (1219022735200733019112389092241384971299463198145433692797340275430550209613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219022735200733019112389092241384971299463198145433692797340275430550209613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219022735200733019112389092241384971299463198145433692797340275430550209613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH3)) = q11EdgeS001G028082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P05AtanDown ^ 2) 2 3 q11EdgeS001G028082P05AtanH3 q11EdgeS001G028082P05AtanH2 q11EdgeS001G028082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_877d79791169164f : q11EdgeS001G028082P05AtanH1 = N3.frac (2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanH1_exact : hsum (-q11EdgeS001G028082P05AtanDown ^ 2) 1 5 = q11EdgeS001G028082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge8 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (-7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P05AtanH1 = N3.frac (2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_877d79791169164f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P05AtanH2 = N3.frac (1219022735200733019112389092241384971299463198145433692797340275430550209613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bc7c9692c765c0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7503494382013291399609 : Int) * (1219022735200733019112389092241384971299463198145433692797340275430550209613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9146930245125176369497719313618055717952426356041162694232096728145048123653165461528705096241317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH2) = N3.frac (-9146930245125176369497719313618055717952426356041162694232096728145048123653165461528705096241317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9146930245125176369497719313618055717952426356041162694232096728145048123653165461528705096241317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH2)) = N3.frac (2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH2)) = q11EdgeS001G028082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P05AtanDown ^ 2) 1 4 q11EdgeS001G028082P05AtanH2 q11EdgeS001G028082P05AtanH1 q11EdgeS001G028082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d0b19d6ac13a312f : q11EdgeS001G028082P05AtanH0 = N3.frac (8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanH0_exact : hsum (-q11EdgeS001G028082P05AtanDown ^ 2) 0 6 = q11EdgeS001G028082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge8 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (-7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P05AtanH0 = N3.frac (8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0b19d6ac13a312f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P05AtanH1 = N3.frac (2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_877d79791169164f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7503494382013291399609 : Int) * (2457918096243525968796752351312214636648171296965892786594600960306518735152986669814992505315503963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18442974626612101582360903793346939354470425637615699750873970707461847726843510475114248824585350327356724285795456150467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH1) = N3.frac (-18442974626612101582360903793346939354470425637615699750873970707461847726843510475114248824585350327356724285795456150467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18442974626612101582360903793346939354470425637615699750873970707461847726843510475114248824585350327356724285795456150467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH1)) = N3.frac (8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P05AtanDown ^ 2)) * q11EdgeS001G028082P05AtanH1)) = q11EdgeS001G028082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P05AtanDown ^ 2) 0 5 q11EdgeS001G028082P05AtanH1 q11EdgeS001G028082P05AtanH0 q11EdgeS001G028082P05AtanH1_exact hBridge33
theorem q11EdgeS001G028082P05AtanP0_exact : (q11EdgeS001G028082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_27abbd681df8091f : q11EdgeS001G028082P05AtanP1 = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanP1_exact : (q11EdgeS001G028082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P05AtanP1 = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27abbd681df8091f
  have hBridge2 : q11EdgeS001G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge10 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7503494382013291399609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P05AtanP0 * (q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7503494382013291399609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7503494382013291399609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P05AtanP0 * (q11EdgeS001G028082P05AtanDown ^ 2)) = q11EdgeS001G028082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05AtanDown ^ 2) 0 q11EdgeS001G028082P05AtanP0 q11EdgeS001G028082P05AtanP1 q11EdgeS001G028082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_594d86f6f9d4370f : q11EdgeS001G028082P05AtanP2 = N3.frac (56302427940905025808590273654579566125352881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanP2_exact : (q11EdgeS001G028082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P05AtanP2 = N3.frac (56302427940905025808590273654579566125352881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_594d86f6f9d4370f
  have hBridge2 : q11EdgeS001G028082P05AtanP1 = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27abbd681df8091f
  have hBridge3 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge10 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7503494382013291399609 : Int) * (7503494382013291399609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (56302427940905025808590273654579566125352881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P05AtanP1 * (q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (56302427940905025808590273654579566125352881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56302427940905025808590273654579566125352881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (56302427940905025808590273654579566125352881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P05AtanP1 * (q11EdgeS001G028082P05AtanDown ^ 2)) = q11EdgeS001G028082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05AtanDown ^ 2) 1 q11EdgeS001G028082P05AtanP1 q11EdgeS001G028082P05AtanP2 q11EdgeS001G028082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0326826bf0d3b3dc : q11EdgeS001G028082P05AtanP3 = N3.frac (422464951748289027219041621442118814665676532197272446927510423529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanP3_exact : (q11EdgeS001G028082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P05AtanP3 = N3.frac (422464951748289027219041621442118814665676532197272446927510423529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0326826bf0d3b3dc
  have hBridge2 : q11EdgeS001G028082P05AtanP2 = N3.frac (56302427940905025808590273654579566125352881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_594d86f6f9d4370f
  have hBridge3 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge10 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56302427940905025808590273654579566125352881 : Int) * (7503494382013291399609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (422464951748289027219041621442118814665676532197272446927510423529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P05AtanP2 * (q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (422464951748289027219041621442118814665676532197272446927510423529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (422464951748289027219041621442118814665676532197272446927510423529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (422464951748289027219041621442118814665676532197272446927510423529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P05AtanP2 * (q11EdgeS001G028082P05AtanDown ^ 2)) = q11EdgeS001G028082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05AtanDown ^ 2) 2 q11EdgeS001G028082P05AtanP2 q11EdgeS001G028082P05AtanP3 q11EdgeS001G028082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67793ad47fbfd8cf : q11EdgeS001G028082P05AtanP4 = N3.frac (3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanP4_exact : (q11EdgeS001G028082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P05AtanP4 = N3.frac (3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67793ad47fbfd8cf
  have hBridge2 : q11EdgeS001G028082P05AtanP3 = N3.frac (422464951748289027219041621442118814665676532197272446927510423529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0326826bf0d3b3dc
  have hBridge3 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge10 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (422464951748289027219041621442118814665676532197272446927510423529 : Int) * (7503494382013291399609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P05AtanP3 * (q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P05AtanP3 * (q11EdgeS001G028082P05AtanDown ^ 2)) = q11EdgeS001G028082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05AtanDown ^ 2) 3 q11EdgeS001G028082P05AtanP3 q11EdgeS001G028082P05AtanP4 q11EdgeS001G028082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e7c5e119582239f2 : q11EdgeS001G028082P05AtanP5 = N3.frac (23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanP5_exact : (q11EdgeS001G028082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P05AtanP5 = N3.frac (23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7c5e119582239f2
  have hBridge2 : q11EdgeS001G028082P05AtanP4 = N3.frac (3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67793ad47fbfd8cf
  have hBridge3 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge10 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3169963392040802944344807302557907424184993571600854837769734927108250899372636775000161 : Int) * (7503494382013291399609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P05AtanP4 * (q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P05AtanP4 * (q11EdgeS001G028082P05AtanDown ^ 2)) = q11EdgeS001G028082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05AtanDown ^ 2) 4 q11EdgeS001G028082P05AtanP4 q11EdgeS001G028082P05AtanP5 q11EdgeS001G028082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_efc7bef0bb6770cd : q11EdgeS001G028082P05AtanP6 = N3.frac (178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanP6_exact : (q11EdgeS001G028082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P05AtanP6 = N3.frac (178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_efc7bef0bb6770cd
  have hBridge2 : q11EdgeS001G028082P05AtanP5 = N3.frac (23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7c5e119582239f2
  have hBridge3 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86622712853 : Int) * (86622712853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7503494382013291399609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P05AtanDown ^ 2) = (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanDown) := pow_two q11EdgeS001G028082P05AtanDown
  have hBridge10 : (q11EdgeS001G028082P05AtanDown ^ 2) = N3.frac (7503494382013291399609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23785802503365961657849835707582343207590588708650799642303970550680738542531227615244901475372038160890337049 : Int) * (7503494382013291399609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P05AtanP5 * (q11EdgeS001G028082P05AtanDown ^ 2)) = N3.frac (178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P05AtanP5 * (q11EdgeS001G028082P05AtanDown ^ 2)) = q11EdgeS001G028082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P05AtanDown ^ 2) 5 q11EdgeS001G028082P05AtanP5 q11EdgeS001G028082P05AtanP6 q11EdgeS001G028082P05AtanP5_exact hBridge19
def q11EdgeS001G028082P05AtanSeries : QI := ⟨((12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Rat) / (45045 * 2 ^ 520)), ((12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G028082P05AtanShifted : QI := ⟨((12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Rat) / (45045 * 2 ^ 520)), ((12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G028082P05AtanPositive : QI := ⟨((4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G028082P05AtanValue : QI := ⟨((205083082987 : Rat) / 137438953472), ((820332331949 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1d89dbe7c766d9de : q11EdgeS001G028082P05AtanSeries.lo = N3.frac (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbc4b5141aad46cb : q11EdgeS001G028082P05AtanSeries.hi = N3.frac (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanSeries_exact : atser q11EdgeS001G028082P05AtanRatio = q11EdgeS001G028082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P05AtanRatio q11EdgeS001G028082P05AtanDown q11EdgeS001G028082P05AtanUp q11EdgeS001G028082P05AtanH0 q11EdgeS001G028082P05AtanP6 q11EdgeS001G028082P05AtanSeries
    q11EdgeS001G028082P05AtanDown_exact q11EdgeS001G028082P05AtanUp_exact q11EdgeS001G028082P05AtanH0_exact q11EdgeS001G028082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P05AtanDown = N3.frac (86622712853) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P05AtanUp = N3.frac (43311356427) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082P05AtanH0 = N3.frac (8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0b19d6ac13a312f
  have hBridge7 : q11EdgeS001G028082P05AtanP6 = N3.frac (178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_efc7bef0bb6770cd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86622712853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86622712853 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (86622712853 : Int) * (8929052852944526161575399027197089205197960146515643772207360699705882162561511228916606900291092235598047766599774608397373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (773458781329874125232292072041788995659288896792962418952355947863619792122620454132178389806993684837947516413550240077726163898535169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanH0) = N3.frac (773458781329874125232292072041788995659288896792962418952355947863619792122620454132178389806993684837947516413550240077726163898535169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86622712853 : Int) * (178476635455684175995796637995430161358656316326278583272429693616609624263530399953501406563193155786039259596399149622944956813841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15460130344047289183939807508060936393586342435045965576891326421782342553976015435208396892655090332428974290203608210561744214309834718998373 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanP6) = N3.frac (15460130344047289183939807508060936393586342435045965576891326421782342553976015435208396892655090332428974290203608210561744214309834718998373) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15460130344047289183939807508060936393586342435045965576891326421782342553976015435208396892655090332428974290203608210561744214309834718998373 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15460130344047289183939807508060936393586342435045965576891326421782342553976015435208396892655090332428974290203608210561744214309834718998373 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanP6) / (13 : Rat)) = N3.frac (15460130344047289183939807508060936393586342435045965576891326421782342553976015435208396892655090332428974290203608210561744214309834718998373) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((773458781329874125232292072041788995659288896792962418952355947863619792122620454132178389806993684837947516413550240077726163898535169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15460130344047289183939807508060936393586342435045965576891326421782342553976015435208396892655090332428974290203608210561744214309834718998373 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanH0) - ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanP6) / (13 : Rat))) = N3.frac (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((773458781329874125232292072041788995659288896792962418952355947863619792122620454132178389806993684837947516413550240077726163898535169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15460130344047289183939807508060936393586342435045965576891326421782342553976015435208396892655090332428974290203608210561744214309834718998373 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12155705785045607709219613868819988801002548551771134307868120480747987715721418275181520878752998258656880445120073550568413271661679972810429275822522236911117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanH0) + ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanP6) / (13 : Rat))) = N3.frac (12155705785045607709219613868819988801002548551771134307868120480747987715721418275181520878752998258656880445120073550568413271661679972810429275822522236911117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43311356427 : Int) * 1099511627776 - (86622712853 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082P05AtanUp - q11EdgeS001G028082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12155705785045607709219613868819988801002548551771134307868120480747987715721418275181520878752998258656880445120073550568413271661679972810429275822522236911117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanH0) + ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P05AtanUp - q11EdgeS001G028082P05AtanDown)) = N3.frac (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P05AtanSeries.lo = N3.frac (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d89dbe7c766d9de
  have hBridge52 : q11EdgeS001G028082P05AtanSeries.hi = N3.frac (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbc4b5141aad46cb
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanH0) - ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanP6) / (13 : Rat))) = q11EdgeS001G028082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanH0) + ((q11EdgeS001G028082P05AtanDown * q11EdgeS001G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P05AtanUp - q11EdgeS001G028082P05AtanDown)) = q11EdgeS001G028082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f327f2d8977e834 : q11EdgeS001G028082P05AtanShifted.lo = N3.frac (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71b20f2e630acfcd : q11EdgeS001G028082P05AtanShifted.hi = N3.frac (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanShifted_exact : atanS q11EdgeS001G028082P05AtanReduced = q11EdgeS001G028082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P05AtanReduced q11EdgeS001G028082P05AtanRatio q11EdgeS001G028082P05AtanIndex q11EdgeS001G028082P05AtanSeries q11EdgeS001G028082P05AtanShifted
    q11EdgeS001G028082P05AtanIndex_exact q11EdgeS001G028082P05AtanRatio_exact q11EdgeS001G028082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P05AtanSeries.lo = N3.frac (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d89dbe7c766d9de
  have hBridge5 : q11EdgeS001G028082P05AtanSeries.hi = N3.frac (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbc4b5141aad46cb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P05AtanSeries.lo) = N3.frac (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P05AtanSeries.hi) = N3.frac (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P05AtanShifted.lo = N3.frac (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f327f2d8977e834
  have hBridge17 : q11EdgeS001G028082P05AtanShifted.hi = N3.frac (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71b20f2e630acfcd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P05AtanSeries.lo) = q11EdgeS001G028082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P05AtanSeries.hi) = q11EdgeS001G028082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_65ce77b294b81c84 : q11EdgeS001G028082P05AtanPositive.lo = N3.frac (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5fc7bb551880949d : q11EdgeS001G028082P05AtanPositive.hi = N3.frac (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P05AtanPositive_exact : atanP q11EdgeS001G028082P05AtanMagnitude = q11EdgeS001G028082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P05AtanMagnitude q11EdgeS001G028082P05AtanReduced q11EdgeS001G028082P05AtanShifted q11EdgeS001G028082P05AtanPositive
    q11EdgeS001G028082P05AtanReduced_exact q11EdgeS001G028082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P05AtanMagnitude = N3.frac (3821412234959561044853) (301061931825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (301061931825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301061931824999999999 rfl
  have hInt7 : (1 : Int) * 301061931825000000000 < (3821412234959561044853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3520350303134561044852 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P05AtanShifted.lo = N3.frac (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f327f2d8977e834
  have hBridge24 : q11EdgeS001G028082P05AtanShifted.hi = N3.frac (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71b20f2e630acfcd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12155705785186226872668597738882572848218581728013579911204464106238438440967743145156657221111317447069375440960967954680777032990005426874902816634144077889037 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P05AtanShifted.hi) = N3.frac (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12155705785045500570516329621105944098136517689481926754515045612206539858829315323547621824966032264466414345344069817776582160656780779923024108667919578186227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P05AtanShifted.lo) = N3.frac (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P05AtanPositive.lo = N3.frac (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65ce77b294b81c84
  have hBridge46 : q11EdgeS001G028082P05AtanPositive.hi = N3.frac (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fc7bb551880949d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P05AtanShifted.hi) = q11EdgeS001G028082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P05AtanShifted.lo) = q11EdgeS001G028082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P05AtanValue_exact : atanI q11EdgeS001G028082P05AtanArgument = q11EdgeS001G028082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P05AtanArgument q11EdgeS001G028082P05AtanMagnitude q11EdgeS001G028082P05AtanPositive q11EdgeS001G028082P05AtanValue
    q11EdgeS001G028082P05AtanMagnitude_exact q11EdgeS001G028082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P05AtanArgument = N3.frac (3821412234959561044853) (301061931825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (301061931825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301061931824999999999 rfl
  have hInt7 : (0 : Int) * 301061931825000000000 ≤ (3821412234959561044853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3821412234959561044853 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P05AtanPositive.lo = N3.frac (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65ce77b294b81c84
  have hBridge10 : q11EdgeS001G028082P05AtanPositive.hi = N3.frac (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fc7bb551880949d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1640664663896 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1507938204332127042904356517397181248120716118311378819349248794177097823452280646924305738186107943141547143012747168825287166688029106219738236434648807360112748749737951232 rfl
  have hInt13 : (4400422907589639919581694751366487649450565103435540357826860967702717277711792641748439000721783701851950854378018953486675797754460048482152741077963587929019001616106936807 : Int) * 1099511627776 < ((1640664663896 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1441059394321507167790526080474802828111256700968818249496248399340709113728690659570032287990299112035686670717771699146916659734159044382005434070620031039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P05AtanPositive.lo) = N3.frac (1640664663896) 1099511627776 := root129_rdn_cert (1640664663896 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1640664663898 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1510185082003112459540261769542261363533282334229296021976380132988855497165645237106512514153046580359986038156744143445706585976097624863410244296165025465878453218101428223 rfl
  have hInt17 : (4400422907592324060796548613066127676241383572335614487892190953831892207570074003097670098475034848640979267066291166239524912233521132944844698701251601201383684629277812249 : Int) * 1099511627776 ≤ (1640664663898 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1438812516650521751154620828329722712698690485050901046869117060528951440015326069387825512023360474817247775573774724526497240446090525738333426209103812934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G028082P05AtanPositive.hi) = N3.frac (1640664663898) 1099511627776 := root129_rup_cert (1640664663898 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P05AtanValue.lo = N3.frac (205083082987) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G028082P05AtanValue.hi = N3.frac (820332331949) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640664663896 : Int) * 137438953472 = (205083082987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P05AtanPositive.lo) = q11EdgeS001G028082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640664663898 : Int) * 549755813888 = (820332331949 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P05AtanPositive.hi) = q11EdgeS001G028082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P05 : EV := ⟨⟨((-767258505481 : Rat) / 1099511627776), ((-767258505479 : Rat) / 1099511627776)⟩, ⟨((933840509753 : Rat) / 2199023255552), ((933840509755 : Rat) / 2199023255552)⟩, ⟨((205083082987 : Rat) / 137438953472), ((820332331949 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G028082P05AtU_exact : edge q11EdgeS001G028082P05U q11EdgeS001G028082Y = q11EdgeS001G028082P05 := by
  refine q11Edge082_exact q11EdgeS001G028082P05U q11EdgeS001G028082Y q11EdgeS001G028082P05LogArgument q11EdgeS001G028082P05AtanArgument q11EdgeS001G028082P05LogValue q11EdgeS001G028082P05AtanValue q11EdgeS001G028082P05
    q11EdgeS001G028082P05LogArgument_exact q11EdgeS001G028082P05AtanArgument_exact q11EdgeS001G028082P05LogValue_exact q11EdgeS001G028082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P05U = N3.frac (3821412234959561044853) (2506913543738235422500) := rfl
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
  have hInt18 : (0 : Int) * 2506913543738235422500 ≤ (3821412234959561044853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3821412234959561044853 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P05LogValue.lo = N3.frac (933840509753) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082P05LogValue.hi = N3.frac (933840509755) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (933840509753 : Int) * (2199023255552 : Int) = (933840509753 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.lo) = N3.frac (933840509753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (933840509755 : Int) * (2199023255552 : Int) = (933840509755 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.hi) = N3.frac (933840509755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P05AtanValue.lo = N3.frac (205083082987) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G028082P05AtanValue.hi = N3.frac (820332331949) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((933840509753 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265182745799 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1265182745799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3821412234959561044853 : Int) * (-1265182745799 : Int) * (5512761182338655602885756190720000 : Int) = (-4834784824256030782454875936322547 : Int) * 2506913543738235422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4834784824256030782454875936322547) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076711168425518672438624256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (205083082987 : Int) * (1076711168425518672438624256 : Int) = (192945966089665660503984375 : Int) * 1002765417495294169 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P05AtanValue.lo) = N3.frac (192945966089665660503984375) (1076711168425518672438624256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076711168425518672438624256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4834784824256030782454875936322547 : Int) * 1076711168425518672438624256 + (192945966089665660503984375 : Int) * 5512761182338655602885756190720000) * (5512761182338655602885756190720000 : Int) = (-3846901477876942600674475936322547 : Int) * 5512761182338655602885756190720000 * 1076711168425518672438624256 := rfl
  have hBridge57 : ((q11EdgeS001G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P05AtanValue.lo)) = N3.frac (-3846901477876942600674475936322547) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((933840509755 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265182745797 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1265182745797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2506913543738235422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3821412234959561044853 : Int) * (-1265182745797 : Int) * (5512761182338655602885756190720000 : Int) = (-4834784824248387957984956814232841 : Int) * 2506913543738235422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4834784824248387957984956814232841) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (820332331949 : Int) * (4306844673702074689754497024 : Int) = (771783864359603460552890625 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P05AtanValue.hi) = N3.frac (771783864359603460552890625) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4834784824248387957984956814232841 : Int) * 4306844673702074689754497024 + (771783864359603460552890625 : Int) * 5512761182338655602885756190720000) * (5512761182338655602885756190720000 : Int) = (-3846901477868095528477256814232841 : Int) * 5512761182338655602885756190720000 * 4306844673702074689754497024 := rfl
  have hBridge77 : ((q11EdgeS001G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P05AtanValue.hi)) = N3.frac (-3846901477868095528477256814232841) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5512761182338655602885756190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-767258505481 : Int) * 5512761182338655602885756190720000 ≤ (-3846901477876942600674475936322547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 450218799180533432625425996054528 rfl
  have hInt80 : (-3846901477876942600674475936322547 : Int) * 1099511627776 < ((-767258505481 : Int)+1) * 5512761182338655602885756190720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5062542383158122170260330194665471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P05AtanValue.lo))) = N3.frac (-767258505481) 1099511627776 := root129_rdn_cert (-767258505481 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5512761182338655602885756190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-767258505479 : Int)-1) * 5512761182338655602885756190720000 < (-3846901477868095528477256814232841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4664916369458067659145992558608383 rfl
  have hInt84 : (-3846901477868095528477256814232841 : Int) * 1099511627776 ≤ (-767258505479 : Int) * 5512761182338655602885756190720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 847844812880587943739763632111616 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P05AtanValue.hi))) = N3.frac (-767258505479) 1099511627776 := root129_rup_cert (-767258505479 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P05.g.lo = N3.frac (-767258505481) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-767258505481 : Int) * 1099511627776 = (-767258505481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P05AtanValue.lo))) = q11EdgeS001G028082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P05.g.hi = N3.frac (-767258505479) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-767258505479 : Int) * 1099511627776 = (-767258505479 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P05AtanValue.hi))) = q11EdgeS001G028082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P05.l.lo = N3.frac (933840509753) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (933840509753 : Int) * 2199023255552 = (933840509753 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.lo) = q11EdgeS001G028082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P05.l.hi = N3.frac (933840509755) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (933840509755 : Int) * 2199023255552 = (933840509755 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P05LogValue.hi) = q11EdgeS001G028082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P05.a.lo = N3.frac (205083082987) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205083082987 : Int) * 137438953472 = (205083082987 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G028082P05AtanValue.lo = q11EdgeS001G028082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P05.a.hi = N3.frac (820332331949) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (820332331949 : Int) * 549755813888 = (820332331949 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G028082P05AtanValue.hi = q11EdgeS001G028082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P05_exact : edge (q11EdgeS001G028082X - pinnedEdge 5) q11EdgeS001G028082Y = q11EdgeS001G028082P05 := by
  rw [q11EdgeS001G028082P05U_exact]
  exact q11EdgeS001G028082P05AtU_exact

end Li2Lean.P0.Q11Data
end
