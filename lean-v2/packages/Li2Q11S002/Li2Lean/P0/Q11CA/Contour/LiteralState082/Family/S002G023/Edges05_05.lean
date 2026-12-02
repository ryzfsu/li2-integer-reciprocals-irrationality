/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G023.Coordinates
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
def q11EdgeS002G023082P05U : Rat := ((3812280540113247651917 : Rat) / 2515820776323402602500)
def q11EdgeS002G023082P05LogArgument : Rat := ((14740897249320044208646195621024713993774889 : Rat) / 6329354178580488148868528323303773006250000)
def q11EdgeS002G023082P05AtanArgument : Rat := ((293252349239480588609 : Rat) / 35032895175000000000)
theorem q11EdgeS002G023082P05U_exact : q11EdgeS002G023082X - pinnedEdge 5 = q11EdgeS002G023082P05U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (28 : Int) * 5031641552646805205000) * (2515820776323402602500 : Int) = (3812280540113247651917 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 5) = N3.frac (3812280540113247651917) (2515820776323402602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P05U = N3.frac (3812280540113247651917) (2515820776323402602500) := rfl
  have hInt9 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3812280540113247651917 : Int) * 2515820776323402602500 = (3812280540113247651917 : Int) * 2515820776323402602500 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 5) = q11EdgeS002G023082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P05LogArgument_exact : q11EdgeS002G023082P05U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P05LogArgument := by
  have hBridge1 : q11EdgeS002G023082P05U = N3.frac (3812280540113247651917) (2515820776323402602500) := rfl
  have hInt2 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3812280540113247651917 : Int) * (3812280540113247651917 : Int) * (6329354178580488148868528323303773006250000 : Int) = (14533482916526155239220570621024713993774889 : Int) * 2515820776323402602500 * 2515820776323402602500 := rfl
  have hBridge6 : (q11EdgeS002G023082P05U * q11EdgeS002G023082P05U) = N3.frac (14533482916526155239220570621024713993774889) (6329354178580488148868528323303773006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05U ^ 2) = (q11EdgeS002G023082P05U * q11EdgeS002G023082P05U) := pow_two q11EdgeS002G023082P05U
  have hBridge8 : (q11EdgeS002G023082P05U ^ 2) = N3.frac (14533482916526155239220570621024713993774889) (6329354178580488148868528323303773006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182171054910000000 : Int) * (182171054910000000 : Int) * (1012696668572878103818964531728603681 : Int) = (33186293247022235108100000000000000 : Int) * 1006328310529361041 * 1006328310529361041 := rfl
  have hBridge14 : (q11EdgeS002G023082Y * q11EdgeS002G023082Y) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G023082Y ^ 2) = (q11EdgeS002G023082Y * q11EdgeS002G023082Y) := pow_two q11EdgeS002G023082Y
  have hBridge16 : (q11EdgeS002G023082Y ^ 2) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := hBridge15.trans hBridge14
  have hInt17 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14533482916526155239220570621024713993774889 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 6329354178580488148868528323303773006250000) * (6329354178580488148868528323303773006250000 : Int) = (14740897249320044208646195621024713993774889 : Int) * 6329354178580488148868528323303773006250000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P05U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (14740897249320044208646195621024713993774889) (6329354178580488148868528323303773006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P05LogArgument = N3.frac (14740897249320044208646195621024713993774889) (6329354178580488148868528323303773006250000) := rfl
  have hInt23 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14740897249320044208646195621024713993774889 : Int) * 6329354178580488148868528323303773006250000 = (14740897249320044208646195621024713993774889 : Int) * 6329354178580488148868528323303773006250000 := rfl
  have hBridge26 : ((q11EdgeS002G023082P05U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P05AtanArgument_exact : q11EdgeS002G023082P05U / q11EdgeS002G023082Y = q11EdgeS002G023082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P05U = N3.frac (3812280540113247651917) (2515820776323402602500) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35032895175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3812280540113247651917 : Int) * 1006328310529361041 * (35032895175000000000 : Int) = (293252349239480588609 : Int) * 2515820776323402602500 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P05U / q11EdgeS002G023082Y) = N3.frac (293252349239480588609) (35032895175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P05AtanArgument = N3.frac (293252349239480588609) (35032895175000000000) := rfl
  have hInt10 : (35032895175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35032895175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293252349239480588609 : Int) * 35032895175000000000 = (293252349239480588609 : Int) * 35032895175000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P05U / q11EdgeS002G023082Y) = q11EdgeS002G023082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P05LogK : Int := 1
def q11EdgeS002G023082P05LogDown : Rat := ((640183321717 : Rat) / 549755813888)
def q11EdgeS002G023082P05LogUp : Rat := ((1280366643435 : Rat) / 1099511627776)
def q11EdgeS002G023082P05LogY : Rat := ((90427507829 : Rat) / 1189939135605)
theorem q11EdgeS002G023082P05LogK_exact : logRed q11EdgeS002G023082P05LogArgument = q11EdgeS002G023082P05LogK := by
  have hBridge1 : q11EdgeS002G023082P05LogArgument = N3.frac (14740897249320044208646195621024713993774889) (6329354178580488148868528323303773006250000) := rfl
  have hInt2 : (6329354178580488148868528323303773006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (934209497771851372645205545312790594484009 : Int) * 14740897249320044208646195621024713993774889 + (-2175749030224477878970297916292647505608009 : Int) * 6329354178580488148868528323303773006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P05LogArgument.num = (14740897249320044208646195621024713993774889 : Int) ∧ q11EdgeS002G023082P05LogArgument.den = (6329354178580488148868528323303773006250000 : Nat) := N3.canonical hInt2 (934209497771851372645205545312790594484009) (-2175749030224477878970297916292647505608009) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14740897249320044208646195621024713993774889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14740897249320044208646195621024713993774889 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14740897249320044208646195621024713993774889 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6329354178580488148868528323303773006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6329354178580488148868528323303773006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6329354178580488148868528323303773006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12658708357160976297737056646607546012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14740897249320044208646195621024713993774889 : Int) * 1 * (12658708357160976297737056646607546012500000 : Int) = (14740897249320044208646195621024713993774889 : Int) * 6329354178580488148868528323303773006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P05LogArgument / pow2z (1 : Int)) = N3.frac (14740897249320044208646195621024713993774889) (12658708357160976297737056646607546012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12658708357160976297737056646607546012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12658708357160976297737056646607546012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14740897249320044208646195621024713993774889 : Int) * 3 ≤ (4 : Int) * 12658708357160976297737056646607546012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6412141680683772565009639723356042068675333 rfl
  have hBridge42 : (q11EdgeS002G023082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12658708357160976297737056646607546012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12658708357160976297737056646607546012499999 rfl
  have hInt45 : (2 : Int) * 12658708357160976297737056646607546012500000 ≤ (14740897249320044208646195621024713993774889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18905275033638180030464473569859049956324667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14740897249320044208646195621024713993774889 : Int) - (Nat.log2 6329354178580488148868528323303773006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G023082P05LogDown_exact : rdn (q11EdgeS002G023082P05LogArgument / pow2z q11EdgeS002G023082P05LogK) = q11EdgeS002G023082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogArgument = N3.frac (14740897249320044208646195621024713993774889) (6329354178580488148868528323303773006250000) := rfl
  have hInt10 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12658708357160976297737056646607546012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14740897249320044208646195621024713993774889 : Int) * 1 * (12658708357160976297737056646607546012500000 : Int) = (14740897249320044208646195621024713993774889 : Int) * 6329354178580488148868528323303773006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P05LogArgument / pow2z q11EdgeS002G023082P05LogK) = N3.frac (14740897249320044208646195621024713993774889) (12658708357160976297737056646607546012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12658708357160976297737056646607546012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1280366643434 : Int) * 12658708357160976297737056646607546012500000 ≤ (14740897249320044208646195621024713993774889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10519057088832892006982881299938128378716864 rfl
  have hInt18 : (14740897249320044208646195621024713993774889 : Int) * 1099511627776 < ((1280366643434 : Int)+1) * 12658708357160976297737056646607546012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139651268328084290754175346669417633783135 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P05LogArgument / pow2z q11EdgeS002G023082P05LogK)) = N3.frac (1280366643434) 1099511627776 := root129_rdn_cert (1280366643434 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P05LogDown = N3.frac (640183321717) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280366643434 : Int) * 549755813888 = (640183321717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P05LogArgument / pow2z q11EdgeS002G023082P05LogK)) = q11EdgeS002G023082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P05LogUp_exact : rup (q11EdgeS002G023082P05LogArgument / pow2z q11EdgeS002G023082P05LogK) = q11EdgeS002G023082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogArgument = N3.frac (14740897249320044208646195621024713993774889) (6329354178580488148868528323303773006250000) := rfl
  have hInt10 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12658708357160976297737056646607546012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14740897249320044208646195621024713993774889 : Int) * 1 * (12658708357160976297737056646607546012500000 : Int) = (14740897249320044208646195621024713993774889 : Int) * 6329354178580488148868528323303773006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P05LogArgument / pow2z q11EdgeS002G023082P05LogK) = N3.frac (14740897249320044208646195621024713993774889) (12658708357160976297737056646607546012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12658708357160976297737056646607546012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1280366643435 : Int)-1) * 12658708357160976297737056646607546012500000 < (14740897249320044208646195621024713993774889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10519057088832892006982881299938128378716863 rfl
  have hInt18 : (14740897249320044208646195621024713993774889 : Int) * 1099511627776 ≤ (1280366643435 : Int) * 12658708357160976297737056646607546012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2139651268328084290754175346669417633783136 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P05LogArgument / pow2z q11EdgeS002G023082P05LogK)) = N3.frac (1280366643435) 1099511627776 := root129_rup_cert (1280366643435 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P05LogUp = N3.frac (1280366643435) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280366643435 : Int) * 1099511627776 = (1280366643435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P05LogArgument / pow2z q11EdgeS002G023082P05LogK)) = q11EdgeS002G023082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P05LogY_exact : logCoordinate q11EdgeS002G023082P05LogDown = q11EdgeS002G023082P05LogY := by
  have hBridge1 : q11EdgeS002G023082P05LogDown = N3.frac (640183321717) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((640183321717 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (90427507829 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P05LogDown - (1 : Rat)) = N3.frac (90427507829) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((640183321717 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1189939135605 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P05LogDown + (1 : Rat)) = N3.frac (1189939135605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90427507829 : Int) * 549755813888 * (1189939135605 : Int) = (90427507829 : Int) * 549755813888 * (1189939135605 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P05LogDown - (1 : Rat)) / (q11EdgeS002G023082P05LogDown + (1 : Rat))) = N3.frac (90427507829) (1189939135605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P05LogDown = ((q11EdgeS002G023082P05LogDown - (1 : Rat)) / (q11EdgeS002G023082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P05LogDown = N3.frac (90427507829) (1189939135605) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt23 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90427507829 : Int) * 1189939135605 = (90427507829 : Int) * 1189939135605 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P05LogDown = q11EdgeS002G023082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P05LogH0 : Rat := ((16263445488359974501029210919496172889012812800121732739952531154308101070144534217500275575316707570670799666241664396916 : Rat) / 16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375)
def q11EdgeS002G023082P05LogH1 : Rat := ((3834529943155993586979578378855365953081927815535079674440942945540254189154535683000987088442301 : Rat) / 11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375)
def q11EdgeS002G023082P05LogH2 : Rat := ((1625927870564208998985059820997765216909911302492737705852719338138757536 : Rat) / 8096092285973224287144352951486919108079212333406012589686123828982359375)
def q11EdgeS002G023082P05LogH3 : Rat := ((820509145172639093280968180931896370870710063621 : Rat) / 5717760415153995924289773940590834882155354394375)
def q11EdgeS002G023082P05LogH4 : Rat := ((193198775536266605833524 : Rat) / 1730611845654235596208475)
def q11EdgeS002G023082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P05LogP1 : Rat := ((8177134172163856293241 : Rat) / 1415955146444374578716025)
def q11EdgeS002G023082P05LogP2 : Rat := ((66865523269569875373543316347738680582284081 : Rat) / 2004928976742310259166544109038344698937591800625)
def q11EdgeS002G023082P05LogP3 : Rat := ((546768355267217332447353867420447337972278714929445105005902196521 : Rat) / 2838889502873727996790877008962945661274529000025484934045783680292515625)
def q11EdgeS002G023082P05LogP4 : Rat := ((4470998202113390476461506130399668818354093723807995672584352914612987762960910986014561 : Rat) / 4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625)
def q11EdgeS002G023082P05LogP5 : Rat := ((36559952182184569076338218917322433168597407903470603725298716372697101147010559880904748471623392357111882201 : Rat) / 5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625)
def q11EdgeS002G023082P05LogP6 : Rat := ((298955634321617987650860699145011806718536539621913672781714204824553207074845988898613668754745532459858868318417795333772504503441 : Rat) / 8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625)
theorem q11EdgeS002G023082P05LogH6_exact : hsum (q11EdgeS002G023082P05LogY ^ 2) 6 0 = q11EdgeS002G023082P05LogH6 := by
  have hBridge1 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt2 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge6 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge8 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P05LogH5_exact : hsum (q11EdgeS002G023082P05LogY ^ 2) 5 1 = q11EdgeS002G023082P05LogH5 := by
  have hBridge1 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt2 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge6 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge8 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8177134172163856293241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1415955146444374578716025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH6)) = q11EdgeS002G023082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 5 0 q11EdgeS002G023082P05LogH6 q11EdgeS002G023082P05LogH5 q11EdgeS002G023082P05LogH6_exact hBridge32
theorem q11EdgeS002G023082P05LogH4_exact : hsum (q11EdgeS002G023082P05LogY ^ 2) 4 2 = q11EdgeS002G023082P05LogH4 := by
  have hBridge1 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt2 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge6 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge8 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogH4 = N3.frac (193198775536266605833524) (1730611845654235596208475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15575506610888120365876275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8177134172163856293241 : Int) * (1 : Int) * (15575506610888120365876275 : Int) = (8177134172163856293241 : Int) * 1415955146444374578716025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH5) = N3.frac (8177134172163856293241) (15575506610888120365876275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15575506610888120365876275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1730611845654235596208475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15575506610888120365876275 + (8177134172163856293241 : Int) * 9) * (1730611845654235596208475 : Int) = (193198775536266605833524 : Int) * 9 * 15575506610888120365876275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH5)) = N3.frac (193198775536266605833524) (1730611845654235596208475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1730611845654235596208475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1730611845654235596208475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193198775536266605833524 : Int) * 1730611845654235596208475 = (193198775536266605833524 : Int) * 1730611845654235596208475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH5)) = q11EdgeS002G023082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 4 1 q11EdgeS002G023082P05LogH5 q11EdgeS002G023082P05LogH4 q11EdgeS002G023082P05LogH5_exact hBridge32
theorem q11EdgeS002G023082P05LogH3_exact : hsum (q11EdgeS002G023082P05LogY ^ 2) 3 3 = q11EdgeS002G023082P05LogH3 := by
  have hBridge1 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt2 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge6 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge8 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogH3 = N3.frac (820509145172639093280968180931896370870710063621) (5717760415153995924289773940590834882155354394375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P05LogH4 = N3.frac (193198775536266605833524) (1730611845654235596208475) := rfl
  have hInt19 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1730611845654235596208475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (816822916450570846327110562941547840307907770625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8177134172163856293241 : Int) * (193198775536266605833524 : Int) * (816822916450570846327110562941547840307907770625 : Int) = (526604103152606707693945427192647223257470428 : Int) * 1415955146444374578716025 * 1730611845654235596208475 := rfl
  have hBridge23 : ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH4) = N3.frac (526604103152606707693945427192647223257470428) (816822916450570846327110562941547840307907770625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (816822916450570846327110562941547840307907770625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5717760415153995924289773940590834882155354394375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 816822916450570846327110562941547840307907770625 + (526604103152606707693945427192647223257470428 : Int) * 7) * (5717760415153995924289773940590834882155354394375 : Int) = (820509145172639093280968180931896370870710063621 : Int) * 7 * 816822916450570846327110562941547840307907770625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH4)) = N3.frac (820509145172639093280968180931896370870710063621) (5717760415153995924289773940590834882155354394375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5717760415153995924289773940590834882155354394375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5717760415153995924289773940590834882155354394375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (820509145172639093280968180931896370870710063621 : Int) * 5717760415153995924289773940590834882155354394375 = (820509145172639093280968180931896370870710063621 : Int) * 5717760415153995924289773940590834882155354394375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH4)) = q11EdgeS002G023082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 3 2 q11EdgeS002G023082P05LogH4 q11EdgeS002G023082P05LogH3 q11EdgeS002G023082P05LogH4_exact hBridge32
theorem q11EdgeS002G023082P05LogH2_exact : hsum (q11EdgeS002G023082P05LogY ^ 2) 2 4 = q11EdgeS002G023082P05LogH2 := by
  have hBridge1 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt2 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge6 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge8 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogH2 = N3.frac (1625927870564208998985059820997765216909911302492737705852719338138757536) (8096092285973224287144352951486919108079212333406012589686123828982359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P05LogH3 = N3.frac (820509145172639093280968180931896370870710063621) (5717760415153995924289773940590834882155354394375) := rfl
  have hInt19 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5717760415153995924289773940590834882155354394375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8096092285973224287144352951486919108079212333406012589686123828982359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8177134172163856293241 : Int) * (820509145172639093280968180931896370870710063621 : Int) * (8096092285973224287144352951486919108079212333406012589686123828982359375 : Int) = (6709413369564141556189230700381395294068835811535187915494572342285661 : Int) * 1415955146444374578716025 * 5717760415153995924289773940590834882155354394375 := rfl
  have hBridge23 : ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH3) = N3.frac (6709413369564141556189230700381395294068835811535187915494572342285661) (8096092285973224287144352951486919108079212333406012589686123828982359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8096092285973224287144352951486919108079212333406012589686123828982359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8096092285973224287144352951486919108079212333406012589686123828982359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8096092285973224287144352951486919108079212333406012589686123828982359375 + (6709413369564141556189230700381395294068835811535187915494572342285661 : Int) * 5) * (8096092285973224287144352951486919108079212333406012589686123828982359375 : Int) = (1625927870564208998985059820997765216909911302492737705852719338138757536 : Int) * 5 * 8096092285973224287144352951486919108079212333406012589686123828982359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH3)) = N3.frac (1625927870564208998985059820997765216909911302492737705852719338138757536) (8096092285973224287144352951486919108079212333406012589686123828982359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8096092285973224287144352951486919108079212333406012589686123828982359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8096092285973224287144352951486919108079212333406012589686123828982359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1625927870564208998985059820997765216909911302492737705852719338138757536 : Int) * 8096092285973224287144352951486919108079212333406012589686123828982359375 = (1625927870564208998985059820997765216909911302492737705852719338138757536 : Int) * 8096092285973224287144352951486919108079212333406012589686123828982359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH3)) = q11EdgeS002G023082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 2 3 q11EdgeS002G023082P05LogH3 q11EdgeS002G023082P05LogH2 q11EdgeS002G023082P05LogH3_exact hBridge32
theorem q11EdgeS002G023082P05LogH1_exact : hsum (q11EdgeS002G023082P05LogY ^ 2) 1 5 = q11EdgeS002G023082P05LogH1 := by
  have hBridge1 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt2 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge6 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge8 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogH1 = N3.frac (3834529943155993586979578378855365953081927815535079674440942945540254189154535683000987088442301) (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P05LogH2 = N3.frac (1625927870564208998985059820997765216909911302492737705852719338138757536) (8096092285973224287144352951486919108079212333406012589686123828982359375) := rfl
  have hInt19 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8096092285973224287144352951486919108079212333406012589686123828982359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8177134172163856293241 : Int) * (1625927870564208998985059820997765216909911302492737705852719338138757536 : Int) * (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 : Int) = (13295430351864204839698529701601936124234364743690054674621705982822757907075455881966214614176 : Int) * 1415955146444374578716025 * 8096092285973224287144352951486919108079212333406012589686123828982359375 := rfl
  have hBridge23 : ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH2) = N3.frac (13295430351864204839698529701601936124234364743690054674621705982822757907075455881966214614176) (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 + (13295430351864204839698529701601936124234364743690054674621705982822757907075455881966214614176 : Int) * 3) * (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 : Int) = (3834529943155993586979578378855365953081927815535079674440942945540254189154535683000987088442301 : Int) * 3 * 11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH2)) = N3.frac (3834529943155993586979578378855365953081927815535079674440942945540254189154535683000987088442301) (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3834529943155993586979578378855365953081927815535079674440942945540254189154535683000987088442301 : Int) * 11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 = (3834529943155993586979578378855365953081927815535079674440942945540254189154535683000987088442301 : Int) * 11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH2)) = q11EdgeS002G023082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 1 4 q11EdgeS002G023082P05LogH2 q11EdgeS002G023082P05LogH1 q11EdgeS002G023082P05LogH2_exact hBridge32
theorem q11EdgeS002G023082P05LogH0_exact : hsum (q11EdgeS002G023082P05LogY ^ 2) 0 6 = q11EdgeS002G023082P05LogH0 := by
  have hBridge1 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt2 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge6 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge8 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P05LogH0 = N3.frac (16263445488359974501029210919496172889012812800121732739952531154308101070144534217500275575316707570670799666241664396916) (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P05LogH1 = N3.frac (3834529943155993586979578378855365953081927815535079674440942945540254189154535683000987088442301) (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375) := rfl
  have hInt19 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8177134172163856293241 : Int) * (3834529943155993586979578378855365953081927815535079674440942945540254189154535683000987088442301 : Int) * (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 : Int) = (31355465832366404549510728174085416414835848893583772282453580126337041491722699705848515311371333716666028474564787541 : Int) * 1415955146444374578716025 * 11463703538412388146419639547461292050873080352374168859298963718672294293742380681357062621484375 := rfl
  have hBridge23 : ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH1) = N3.frac (31355465832366404549510728174085416414835848893583772282453580126337041491722699705848515311371333716666028474564787541) (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 + (31355465832366404549510728174085416414835848893583772282453580126337041491722699705848515311371333716666028474564787541 : Int) * 1) * (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 : Int) = (16263445488359974501029210919496172889012812800121732739952531154308101070144534217500275575316707570670799666241664396916 : Int) * 1 * 16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH1)) = N3.frac (16263445488359974501029210919496172889012812800121732739952531154308101070144534217500275575316707570670799666241664396916) (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16263445488359974501029210919496172889012812800121732739952531154308101070144534217500275575316707570670799666241664396916 : Int) * 16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 = (16263445488359974501029210919496172889012812800121732739952531154308101070144534217500275575316707570670799666241664396916 : Int) * 16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P05LogY ^ 2) * q11EdgeS002G023082P05LogH1)) = q11EdgeS002G023082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 0 5 q11EdgeS002G023082P05LogH1 q11EdgeS002G023082P05LogH0 q11EdgeS002G023082P05LogH1_exact hBridge32
theorem q11EdgeS002G023082P05LogP0_exact : (q11EdgeS002G023082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P05LogP0 := by
  have hBridge1 : q11EdgeS002G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P05LogP1_exact : (q11EdgeS002G023082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P05LogP1 := by
  have hBridge1 : q11EdgeS002G023082P05LogP1 = N3.frac (8177134172163856293241) (1415955146444374578716025) := rfl
  have hBridge2 : q11EdgeS002G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt4 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge8 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge10 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8177134172163856293241 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1 * 1415955146444374578716025 := rfl
  have hBridge15 : (q11EdgeS002G023082P05LogP0 * (q11EdgeS002G023082P05LogY ^ 2)) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8177134172163856293241 : Int) * 1415955146444374578716025 = (8177134172163856293241 : Int) * 1415955146444374578716025 := rfl
  have hBridge19 : (q11EdgeS002G023082P05LogP0 * (q11EdgeS002G023082P05LogY ^ 2)) = q11EdgeS002G023082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 0 q11EdgeS002G023082P05LogP0 q11EdgeS002G023082P05LogP1 q11EdgeS002G023082P05LogP0_exact hBridge19
theorem q11EdgeS002G023082P05LogP2_exact : (q11EdgeS002G023082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P05LogP2 := by
  have hBridge1 : q11EdgeS002G023082P05LogP2 = N3.frac (66865523269569875373543316347738680582284081) (2004928976742310259166544109038344698937591800625) := rfl
  have hBridge2 : q11EdgeS002G023082P05LogP1 = N3.frac (8177134172163856293241) (1415955146444374578716025) := rfl
  have hBridge3 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt4 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge8 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge10 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge9.trans hBridge8
  have hInt11 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2004928976742310259166544109038344698937591800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8177134172163856293241 : Int) * (8177134172163856293241 : Int) * (2004928976742310259166544109038344698937591800625 : Int) = (66865523269569875373543316347738680582284081 : Int) * 1415955146444374578716025 * 1415955146444374578716025 := rfl
  have hBridge15 : (q11EdgeS002G023082P05LogP1 * (q11EdgeS002G023082P05LogY ^ 2)) = N3.frac (66865523269569875373543316347738680582284081) (2004928976742310259166544109038344698937591800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2004928976742310259166544109038344698937591800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2004928976742310259166544109038344698937591800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66865523269569875373543316347738680582284081 : Int) * 2004928976742310259166544109038344698937591800625 = (66865523269569875373543316347738680582284081 : Int) * 2004928976742310259166544109038344698937591800625 := rfl
  have hBridge19 : (q11EdgeS002G023082P05LogP1 * (q11EdgeS002G023082P05LogY ^ 2)) = q11EdgeS002G023082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 1 q11EdgeS002G023082P05LogP1 q11EdgeS002G023082P05LogP2 q11EdgeS002G023082P05LogP1_exact hBridge19
theorem q11EdgeS002G023082P05LogP3_exact : (q11EdgeS002G023082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P05LogP3 := by
  have hBridge1 : q11EdgeS002G023082P05LogP3 = N3.frac (546768355267217332447353867420447337972278714929445105005902196521) (2838889502873727996790877008962945661274529000025484934045783680292515625) := rfl
  have hBridge2 : q11EdgeS002G023082P05LogP2 = N3.frac (66865523269569875373543316347738680582284081) (2004928976742310259166544109038344698937591800625) := rfl
  have hBridge3 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt4 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge8 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge10 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge9.trans hBridge8
  have hInt11 : (2004928976742310259166544109038344698937591800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2838889502873727996790877008962945661274529000025484934045783680292515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66865523269569875373543316347738680582284081 : Int) * (8177134172163856293241 : Int) * (2838889502873727996790877008962945661274529000025484934045783680292515625 : Int) = (546768355267217332447353867420447337972278714929445105005902196521 : Int) * 2004928976742310259166544109038344698937591800625 * 1415955146444374578716025 := rfl
  have hBridge15 : (q11EdgeS002G023082P05LogP2 * (q11EdgeS002G023082P05LogY ^ 2)) = N3.frac (546768355267217332447353867420447337972278714929445105005902196521) (2838889502873727996790877008962945661274529000025484934045783680292515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2838889502873727996790877008962945661274529000025484934045783680292515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2838889502873727996790877008962945661274529000025484934045783680292515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (546768355267217332447353867420447337972278714929445105005902196521 : Int) * 2838889502873727996790877008962945661274529000025484934045783680292515625 = (546768355267217332447353867420447337972278714929445105005902196521 : Int) * 2838889502873727996790877008962945661274529000025484934045783680292515625 := rfl
  have hBridge19 : (q11EdgeS002G023082P05LogP2 * (q11EdgeS002G023082P05LogY ^ 2)) = q11EdgeS002G023082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 2 q11EdgeS002G023082P05LogP2 q11EdgeS002G023082P05LogP3 q11EdgeS002G023082P05LogP2_exact hBridge19
theorem q11EdgeS002G023082P05LogP4_exact : (q11EdgeS002G023082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P05LogP4 := by
  have hBridge1 : q11EdgeS002G023082P05LogP4 = N3.frac (4470998202113390476461506130399668818354093723807995672584352914612987762960910986014561) (4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625) := rfl
  have hBridge2 : q11EdgeS002G023082P05LogP3 = N3.frac (546768355267217332447353867420447337972278714929445105005902196521) (2838889502873727996790877008962945661274529000025484934045783680292515625) := rfl
  have hBridge3 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt4 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge8 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge10 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge9.trans hBridge8
  have hInt11 : (2838889502873727996790877008962945661274529000025484934045783680292515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (546768355267217332447353867420447337972278714929445105005902196521 : Int) * (8177134172163856293241 : Int) * (4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625 : Int) = (4470998202113390476461506130399668818354093723807995672584352914612987762960910986014561 : Int) * 2838889502873727996790877008962945661274529000025484934045783680292515625 * 1415955146444374578716025 := rfl
  have hBridge15 : (q11EdgeS002G023082P05LogP3 * (q11EdgeS002G023082P05LogY ^ 2)) = N3.frac (4470998202113390476461506130399668818354093723807995672584352914612987762960910986014561) (4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4470998202113390476461506130399668818354093723807995672584352914612987762960910986014561 : Int) * 4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625 = (4470998202113390476461506130399668818354093723807995672584352914612987762960910986014561 : Int) * 4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625 := rfl
  have hBridge19 : (q11EdgeS002G023082P05LogP3 * (q11EdgeS002G023082P05LogY ^ 2)) = q11EdgeS002G023082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 3 q11EdgeS002G023082P05LogP3 q11EdgeS002G023082P05LogP4 q11EdgeS002G023082P05LogP3_exact hBridge19
theorem q11EdgeS002G023082P05LogP5_exact : (q11EdgeS002G023082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P05LogP5 := by
  have hBridge1 : q11EdgeS002G023082P05LogP5 = N3.frac (36559952182184569076338218917322433168597407903470603725298716372697101147010559880904748471623392357111882201) (5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625) := rfl
  have hBridge2 : q11EdgeS002G023082P05LogP4 = N3.frac (4470998202113390476461506130399668818354093723807995672584352914612987762960910986014561) (4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625) := rfl
  have hBridge3 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt4 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge8 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge10 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge9.trans hBridge8
  have hInt11 : (4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4470998202113390476461506130399668818354093723807995672584352914612987762960910986014561 : Int) * (8177134172163856293241 : Int) * (5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625 : Int) = (36559952182184569076338218917322433168597407903470603725298716372697101147010559880904748471623392357111882201 : Int) * 4019740201780967272121172308850063446410041162520812457156779485768207090013562057099229750390625 * 1415955146444374578716025 := rfl
  have hBridge15 : (q11EdgeS002G023082P05LogP4 * (q11EdgeS002G023082P05LogY ^ 2)) = N3.frac (36559952182184569076338218917322433168597407903470603725298716372697101147010559880904748471623392357111882201) (5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36559952182184569076338218917322433168597407903470603725298716372697101147010559880904748471623392357111882201 : Int) * 5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625 = (36559952182184569076338218917322433168597407903470603725298716372697101147010559880904748471623392357111882201 : Int) * 5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625 := rfl
  have hBridge19 : (q11EdgeS002G023082P05LogP4 * (q11EdgeS002G023082P05LogY ^ 2)) = q11EdgeS002G023082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 4 q11EdgeS002G023082P05LogP4 q11EdgeS002G023082P05LogP5 q11EdgeS002G023082P05LogP4_exact hBridge19
theorem q11EdgeS002G023082P05LogP6_exact : (q11EdgeS002G023082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P05LogP6 := by
  have hBridge1 : q11EdgeS002G023082P05LogP6 = N3.frac (298955634321617987650860699145011806718536539621913672781714204824553207074845988898613668754745532459858868318417795333772504503441) (8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625) := rfl
  have hBridge2 : q11EdgeS002G023082P05LogP5 = N3.frac (36559952182184569076338218917322433168597407903470603725298716372697101147010559880904748471623392357111882201) (5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625) := rfl
  have hBridge3 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hInt4 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge8 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge10 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge9.trans hBridge8
  have hInt11 : (5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36559952182184569076338218917322433168597407903470603725298716372697101147010559880904748471623392357111882201 : Int) * (8177134172163856293241 : Int) * (8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625 : Int) = (298955634321617987650860699145011806718536539621913672781714204824553207074845988898613668754745532459858868318417795333772504503441 : Int) * 5691771826081109332531842924229822880001888021859221066585611616920878295761375467278565332729143875295605301554697265625 * 1415955146444374578716025 := rfl
  have hBridge15 : (q11EdgeS002G023082P05LogP5 * (q11EdgeS002G023082P05LogY ^ 2)) = N3.frac (298955634321617987650860699145011806718536539621913672781714204824553207074845988898613668754745532459858868318417795333772504503441) (8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298955634321617987650860699145011806718536539621913672781714204824553207074845988898613668754745532459858868318417795333772504503441 : Int) * 8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625 = (298955634321617987650860699145011806718536539621913672781714204824553207074845988898613668754745532459858868318417795333772504503441 : Int) * 8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625 := rfl
  have hBridge19 : (q11EdgeS002G023082P05LogP5 * (q11EdgeS002G023082P05LogY ^ 2)) = q11EdgeS002G023082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05LogY ^ 2) 5 q11EdgeS002G023082P05LogP5 q11EdgeS002G023082P05LogP6 q11EdgeS002G023082P05LogP5_exact hBridge19
def q11EdgeS002G023082P05LogPositive : QI := ⟨((464778711487 : Rat) / 549755813888), ((7262167367 : Rat) / 8589934592)⟩
theorem q11EdgeS002G023082P05LogPositive_exact : logPos q11EdgeS002G023082P05LogArgument q11EdgeS002G023082P05LogK = q11EdgeS002G023082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P05LogArgument q11EdgeS002G023082P05LogK q11EdgeS002G023082P05LogDown q11EdgeS002G023082P05LogUp q11EdgeS002G023082P05LogY q11EdgeS002G023082P05LogH0 q11EdgeS002G023082P05LogP6 q11EdgeS002G023082P05LogPositive
    q11EdgeS002G023082P05LogDown_exact q11EdgeS002G023082P05LogUp_exact q11EdgeS002G023082P05LogY_exact q11EdgeS002G023082P05LogH0_exact q11EdgeS002G023082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P05LogDown = N3.frac (640183321717) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082P05LogUp = N3.frac (1280366643435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P05LogY = N3.frac (90427507829) (1189939135605) := rfl
  have hBridge7 : q11EdgeS002G023082P05LogH0 = N3.frac (16263445488359974501029210919496172889012812800121732739952531154308101070144534217500275575316707570670799666241664396916) (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375) := rfl
  have hBridge8 : q11EdgeS002G023082P05LogP6 = N3.frac (298955634321617987650860699145011806718536539621913672781714204824553207074845988898613668754745532459858868318417795333772504503441) (8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (640183321717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640183321716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1189939135605 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189939135604 rfl
  have hInt15 : (0 : Int) * 1189939135605 ≤ (90427507829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90427507829 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G023082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90427507829 : Int) * (16263445488359974501029210919496172889012812800121732739952531154308101070144534217500275575316707570670799666241664396916 : Int) * (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 : Int) = (1470662844225186322562059338980432462656743677564319399495103132044562216598618146114564558396609053001337307600758694258112153455364 : Int) * 1189939135605 * 16232090022527608096479700191322087472597976951228148967670077574181764028652811517794427060005336236954133637767099609375 := rfl
  have hBridge21 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0) = N3.frac (1470662844225186322562059338980432462656743677564319399495103132044562216598618146114564558396609053001337307600758694258112153455364) (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1470662844225186322562059338980432462656743677564319399495103132044562216598618146114564558396609053001337307600758694258112153455364 : Int) * (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 : Int) = (2941325688450372645124118677960864925313487355128638798990206264089124433197236292229129116793218106002674615201517388516224306910728 : Int) * 1 * 19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) = N3.frac (2941325688450372645124118677960864925313487355128638798990206264089124433197236292229129116793218106002674615201517388516224306910728) (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9590068871307033346047113946188264895971053944045188985663434901584028069717550475474974016119115564151499753076005961767516072226182889190229154981689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90427507829 : Int) * (298955634321617987650860699145011806718536539621913672781714204824553207074845988898613668754745532459858868318417795333772504503441 : Int) * (9590068871307033346047113946188264895971053944045188985663434901584028069717550475474974016119115564151499753076005961767516072226182889190229154981689453125 : Int) = (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589 : Int) * 1189939135605 * 8059293609526642480149621472612331474450240181404567113353803426260938125066105091005331492069037641534272238174409868175314783625565390869140625 := rfl
  have hBridge31 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) = N3.frac (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589) (9590068871307033346047113946188264895971053944045188985663434901584028069717550475474974016119115564151499753076005961767516072226182889190229154981689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1189939135605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90427507829 : Int) * (90427507829 : Int) * (1415955146444374578716025 : Int) = (8177134172163856293241 : Int) * 1189939135605 * 1189939135605 := rfl
  have hBridge36 : (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) = N3.frac (8177134172163856293241) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G023082P05LogY ^ 2) = (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogY) := pow_two q11EdgeS002G023082P05LogY
  have hBridge38 : (q11EdgeS002G023082P05LogY ^ 2) = N3.frac (8177134172163856293241) (1415955146444374578716025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1415955146444374578716025 - (8177134172163856293241 : Int) * 1) * (1415955146444374578716025 : Int) = (1407778012272210722422784 : Int) * 1 * 1415955146444374578716025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2)) = N3.frac (1407778012272210722422784) (1415955146444374578716025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9590068871307033346047113946188264895971053944045188985663434901584028069717550475474974016119115564151499753076005961767516072226182889190229154981689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1415955146444374578716025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9534686269620892798257044679422783722589212350574656719234339038527445458974842815055965005315561720421456380001417104017347233243463737123065036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1407778012272210722422784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589 : Int) * 1415955146444374578716025 * (9534686269620892798257044679422783722589212350574656719234339038527445458974842815055965005315561720421456380001417104017347233243463737123065036800000000000 : Int) = (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589 : Int) * 9590068871307033346047113946188264895971053944045188985663434901584028069717550475474974016119115564151499753076005961767516072226182889190229154981689453125 * (1407778012272210722422784 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))) = N3.frac (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589) (9534686269620892798257044679422783722589212350574656719234339038527445458974842815055965005315561720421456380001417104017347233243463737123065036800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9534686269620892798257044679422783722589212350574656719234339038527445458974842815055965005315561720421456380001417104017347233243463737123065036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589 : Int) * (4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000 : Int) = (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589 : Int) * 1 * 9534686269620892798257044679422783722589212350574656719234339038527445458974842815055965005315561720421456380001417104017347233243463737123065036800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2)))) = N3.frac (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589) (4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G023082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G023082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G023082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G023082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1280366643435 : Int) * 549755813888 - (640183321717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G023082P05LogUp - q11EdgeS002G023082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1280366643434 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (640183321717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1280366643434 : Int) = (1 : Int) * 1099511627776 * (640183321717 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G023082P05LogUp - q11EdgeS002G023082P05LogDown) / q11EdgeS002G023082P05LogDown) = N3.frac (1) (1280366643434) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (367085421380404372732896220157777173319684675497124283690522052983306650170531448379654652704649126236226070630054558504667868479873353879238003916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2941325688450372645124118677960864925313487355128638798990206264089124433197236292229129116793218106002674615201517388516224306910728 : Int) * 4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000 - (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589 : Int) * 19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875) * (367085421380404372732896220157777173319684675497124283690522052983306650170531448379654652704649126236226070630054558504667868479873353879238003916800000000000 : Int) = (55899904020277992669269891364005159109693217602667806882564931264224503891034274011062609833076506570849461370721851100972418945683548834936456264924136212799 : Int) * 19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 * 4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) = N3.frac (55899904020277992669269891364005159109693217602667806882564931264224503891034274011062609833076506570849461370721851100972418945683548834936456264924136212799) (367085421380404372732896220157777173319684675497124283690522052983306650170531448379654652704649126236226070630054558504667868479873353879238003916800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G023082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (367085421380404372732896220157777173319684675497124283690522052983306650170531448379654652704649126236226070630054558504667868479873353879238003916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((55899904020277992669269891364005159109693217602667806882564931264224503891034274011062609833076506570849461370721851100972418945683548834936456264924136212799 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 367085421380404372732896220157777173319684675497124283690522052983306650170531448379654652704649126236226070630054558504667868479873353879238003916800000000000) * (3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 : Int) = (3030704383542624519004552278803993493705079890489697997170710745529374542577972428928396576244710049875605536867063391874374655474670207893094587925453830001728846919 : Int) * 367085421380404372732896220157777173319684675497124283690522052983306650170531448379654652704649126236226070630054558504667868479873353879238003916800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) + ((q11EdgeS002G023082P05LogK : Rat) * L2.lo)) = N3.frac (3030704383542624519004552278803993493705079890489697997170710745529374542577972428928396576244710049875605536867063391874374655474670207893094587925453830001728846919) (3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2941325688450372645124118677960864925313487355128638798990206264089124433197236292229129116793218106002674615201517388516224306910728 : Int) * 4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000 + (27033812963141771682245431190523968758337897736083167345430605464812794704187693850098634618566164317416661443098805252437632819089848784939589 : Int) * 19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875) * (73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000 : Int) = (11179980804056431175293243039368844981219311658771318183763257614399140040855171036289410947585884352116144112005346653366931232338484846078119220327403381901 : Int) * 19315199170469046955573253889091357889287435817016136825733505199445143553409208990137288611868971268488585238956236691487620654296875 * 4767343134810446399128522339711391861294606175287328359617169519263722729487421407527982502657780860210728190000708552008673616621731868561532518400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) = N3.frac (11179980804056431175293243039368844981219311658771318183763257614399140040855171036289410947585884352116144112005346653366931232338484846078119220327403381901) (73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1280366643434 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11179980804056431175293243039368844981219311658771318183763257614399140040855171036289410947585884352116144112005346653366931232338484846078119220327403381901 : Int) * 1280366643434 + (1 : Int) * 73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000) * (73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000 : Int) = (11179980804113771847711241219533218440174081814773864625762621464516547777512136077454563718447515295110792244202561295073603496214573510451228939367403381901 : Int) * 73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000 * 1280366643434 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) + ((q11EdgeS002G023082P05LogUp - q11EdgeS002G023082P05LogDown) / q11EdgeS002G023082P05LogDown)) = N3.frac (11179980804113771847711241219533218440174081814773864625762621464516547777512136077454563718447515295110792244202561295073603496214573510451228939367403381901) (73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G023082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11179980804113771847711241219533218440174081814773864625762621464516547777512136077454563718447515295110792244202561295073603496214573510451228939367403381901 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000) * (3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 : Int) = (3030704383545465012848823764693069054876076840600628596971178135508430785548840870619739500163963969339317983185379842075857317642828150039816817421476818776975311801 : Int) * 73417084276080874546579244031555434663936935099424856738104410596661330034106289675930930540929825247245214126010911700933573695974670775847600783360000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) + ((q11EdgeS002G023082P05LogUp - q11EdgeS002G023082P05LogDown) / q11EdgeS002G023082P05LogDown)) + ((q11EdgeS002G023082P05LogK : Rat) * L2.hi)) = N3.frac (3030704383545465012848823764693069054876076840600628596971178135508430785548840870619739500163963969339317983185379842075857317642828150039816817421476818776975311801) (3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (929557422974 : Int) * 3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 ≤ (3030704383542624519004552278803993493705079890489697997170710745529374542577972428928396576244710049875605536867063391874374655474670207893094587925453830001728846919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1208436350020924342487223838295798682351163745418947572169438702264005906386676245875103011280239195910359510027562678847915980249916614301634000734469370085212422144 rfl
  have hInt114 : (3030704383542624519004552278803993493705079890489697997170710745529374542577972428928396576244710049875605536867063391874374655474670207893094587925453830001728846919 : Int) * 1099511627776 < ((929557422974 : Int)+1) * 3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376382218147087109982465811682494025848881913732656760745815721401098099184919929707461956538599927490285710969063869049231172873846607175299631265530629914787577855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) + ((q11EdgeS002G023082P05LogK : Rat) * L2.lo))) = N3.frac (929557422974) 1099511627776 := root129_rdn_cert (929557422974 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((929557422976 : Int)-1) * 3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 < (3030704383545465012848823764693069054876076840600628596971178135508430785548840870619739500163963969339317983185379842075857317642828150039816817421476818776975311801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746773792255562192777219027301023271351885643047264000732504535753420373212080916170740620475880887952852693941181180104001232331147768920776875322286588082652184575 rfl
  have hInt118 : (3030704383545465012848823764693069054876076840600628596971178135508430785548840870619739500163963969339317983185379842075857317642828150039816817421476818776975311801 : Int) * 1099511627776 ≤ (929557422976 : Int) * 3584818568168011452469689649978292708200045659151604332915254423665104005571596175582564967818839123400645220996626547897147153123763221476933632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2838044775912449259692470622677269436848160016104340332182749887911683632359515259411824347342958235447792527055445367793145920792615452556156756677713411917347815424 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) + ((q11EdgeS002G023082P05LogUp - q11EdgeS002G023082P05LogDown) / q11EdgeS002G023082P05LogDown)) + ((q11EdgeS002G023082P05LogK : Rat) * L2.hi))) = N3.frac (929557422976) 1099511627776 := root129_rup_cert (929557422976 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G023082P05LogPositive.lo = N3.frac (464778711487) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G023082P05LogPositive.hi = N3.frac (7262167367) (8589934592) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (929557422974 : Int) * 549755813888 = (464778711487 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) + ((q11EdgeS002G023082P05LogK : Rat) * L2.lo))) = q11EdgeS002G023082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (929557422976 : Int) * 8589934592 = (7262167367 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P05LogY * q11EdgeS002G023082P05LogP6) / ((1 : Rat) - (q11EdgeS002G023082P05LogY ^ 2))))) + ((q11EdgeS002G023082P05LogUp - q11EdgeS002G023082P05LogDown) / q11EdgeS002G023082P05LogDown)) + ((q11EdgeS002G023082P05LogK : Rat) * L2.hi))) = q11EdgeS002G023082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G023082P05LogValue : QI := ⟨((464778711487 : Rat) / 549755813888), ((7262167367 : Rat) / 8589934592)⟩
theorem q11EdgeS002G023082P05LogValue_exact : logI q11EdgeS002G023082P05LogArgument = q11EdgeS002G023082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P05LogArgument q11EdgeS002G023082P05LogK q11EdgeS002G023082P05LogPositive q11EdgeS002G023082P05LogValue q11EdgeS002G023082P05LogK_exact q11EdgeS002G023082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P05LogArgument = N3.frac (14740897249320044208646195621024713993774889) (6329354178580488148868528323303773006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6329354178580488148868528323303773006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6329354178580488148868528323303773006249999 rfl
  have hInt7 : (0 : Int) * 6329354178580488148868528323303773006250000 < (14740897249320044208646195621024713993774889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14740897249320044208646195621024713993774888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P05LogPositive.lo = N3.frac (464778711487) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G023082P05LogPositive.hi = N3.frac (7262167367) (8589934592) := rfl
  have hBridge11 : q11EdgeS002G023082P05LogValue.lo = N3.frac (464778711487) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G023082P05LogValue.hi = N3.frac (7262167367) (8589934592) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (464778711487 : Int) * 549755813888 = (464778711487 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G023082P05LogPositive.lo = q11EdgeS002G023082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7262167367 : Int) * 8589934592 = (7262167367 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS002G023082P05LogPositive.hi = q11EdgeS002G023082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P05AtanMagnitude : Rat := ((293252349239480588609 : Rat) / 35032895175000000000)
def q11EdgeS002G023082P05AtanReduced : Rat := ((35032895175000000000 : Rat) / 293252349239480588609)
def q11EdgeS002G023082P05AtanRatio : Rat := ((35032895175000000000 : Rat) / 293252349239480588609)
def q11EdgeS002G023082P05AtanDown : Rat := ((131351294199 : Rat) / 1099511627776)
def q11EdgeS002G023082P05AtanUp : Rat := ((16418911775 : Rat) / 137438953472)
def q11EdgeS002G023082P05AtanIndex : Nat := 0
theorem q11EdgeS002G023082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P05AtanArgument = q11EdgeS002G023082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P05AtanArgument = N3.frac (293252349239480588609) (35032895175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (35032895175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35032895174999999999 rfl
  have hInt5 : (0 : Int) * 35032895175000000000 ≤ (293252349239480588609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293252349239480588609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P05AtanMagnitude = N3.frac (293252349239480588609) (35032895175000000000) := rfl
  have hInt8 : (35032895175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35032895175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (293252349239480588609 : Int) * 35032895175000000000 = (293252349239480588609 : Int) * 35032895175000000000 := rfl
  have hBridge11 : q11EdgeS002G023082P05AtanArgument = q11EdgeS002G023082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P05AtanMagnitude = q11EdgeS002G023082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P05AtanMagnitude = N3.frac (293252349239480588609) (35032895175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (35032895175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35032895174999999999 rfl
  have hInt5 : (1 : Int) * 35032895175000000000 < (293252349239480588609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258219454064480588608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (35032895175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 35032895175000000000 * (293252349239480588609 : Int) = (35032895175000000000 : Int) * 1 * (293252349239480588609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P05AtanMagnitude) = N3.frac (35032895175000000000) (293252349239480588609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P05AtanReduced = N3.frac (35032895175000000000) (293252349239480588609) := rfl
  have hInt14 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35032895175000000000 : Int) * 293252349239480588609 = (35032895175000000000 : Int) * 293252349239480588609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P05AtanMagnitude) = q11EdgeS002G023082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P05AtanIndex_exact : atIdx q11EdgeS002G023082P05AtanReduced = q11EdgeS002G023082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P05AtanReduced = N3.frac (35032895175000000000) (293252349239480588609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (293252349239480588609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293252349239480588608 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (35032895175000000000 : Int) * 8 < (1 : Int) * 293252349239480588609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989187839480588608 rfl
  have hBridge13 : q11EdgeS002G023082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082P05AtanIndex]
theorem q11EdgeS002G023082P05AtanRatio_exact : (q11EdgeS002G023082P05AtanReduced - (q11EdgeS002G023082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P05AtanReduced * ((q11EdgeS002G023082P05AtanIndex : Rat) / 4)) = q11EdgeS002G023082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P05AtanReduced = N3.frac (35032895175000000000) (293252349239480588609) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((35032895175000000000 : Int) * 1 - (0 : Int) * 293252349239480588609) * (293252349239480588609 : Int) = (35032895175000000000 : Int) * 293252349239480588609 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082P05AtanReduced - ((q11EdgeS002G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (35032895175000000000) (293252349239480588609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35032895175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 293252349239480588609 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082P05AtanReduced * ((q11EdgeS002G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P05AtanReduced * ((q11EdgeS002G023082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (35032895175000000000 : Int) * 1 * (293252349239480588609 : Int) = (35032895175000000000 : Int) * 293252349239480588609 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P05AtanReduced - ((q11EdgeS002G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P05AtanReduced * ((q11EdgeS002G023082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (35032895175000000000) (293252349239480588609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P05AtanRatio = N3.frac (35032895175000000000) (293252349239480588609) := rfl
  have hInt35 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (293252349239480588609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (35032895175000000000 : Int) * 293252349239480588609 = (35032895175000000000 : Int) * 293252349239480588609 := rfl
  have hBridge38 : ((q11EdgeS002G023082P05AtanReduced - ((q11EdgeS002G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P05AtanReduced * ((q11EdgeS002G023082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P05AtanDown_exact : rdn q11EdgeS002G023082P05AtanRatio = q11EdgeS002G023082P05AtanDown := by
  have hBridge1 : q11EdgeS002G023082P05AtanRatio = N3.frac (35032895175000000000) (293252349239480588609) := rfl
  have hInt2 : 0 < (293252349239480588609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131351294199 : Int) * 293252349239480588609 ≤ (35032895175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67317680469552820809 rfl
  have hInt4 : (35032895175000000000 : Int) * 1099511627776 < ((131351294199 : Int)+1) * 293252349239480588609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225934668769927767799 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P05AtanRatio) = N3.frac (131351294199) 1099511627776 := root129_rdn_cert (131351294199 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131351294199 : Int) * 1099511627776 = (131351294199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P05AtanRatio) = q11EdgeS002G023082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P05AtanUp_exact : rup q11EdgeS002G023082P05AtanRatio = q11EdgeS002G023082P05AtanUp := by
  have hBridge1 : q11EdgeS002G023082P05AtanRatio = N3.frac (35032895175000000000) (293252349239480588609) := rfl
  have hInt2 : 0 < (293252349239480588609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131351294200 : Int)-1) * 293252349239480588609 < (35032895175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67317680469552820808 rfl
  have hInt4 : (35032895175000000000 : Int) * 1099511627776 ≤ (131351294200 : Int) * 293252349239480588609 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225934668769927767800 rfl
  have hBridge5 : (rup q11EdgeS002G023082P05AtanRatio) = N3.frac (131351294200) 1099511627776 := root129_rup_cert (131351294200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P05AtanUp = N3.frac (16418911775) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131351294200 : Int) * 137438953472 = (16418911775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P05AtanRatio) = q11EdgeS002G023082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P05AtanH0 : Rat := ((989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G023082P05AtanH1 : Rat := ((815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G023082P05AtanH2 : Rat := ((134675584483633194766203830979008016452087002232065858063416485727777009677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G023082P05AtanH3 : Rat := ((15900151700027214639948369224798673861359301408615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G023082P05AtanH4 : Rat := ((13142905553371150662303527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G023082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P05AtanP1 : Rat := ((17253162487752251051601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G023082P05AtanP2 : Rat := ((297671615828781444418143230628008810364663201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G023082P05AtanP3 : Rat := ((5135776755885731217795754047590095035292863029124051768242436834801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G023082P05AtanP4 : Rat := ((88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G023082P05AtanP5 : Rat := ((1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G023082P05AtanP6 : Rat := ((26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G023082P05AtanH6_exact : hsum (-q11EdgeS002G023082P05AtanDown ^ 2) 6 0 = q11EdgeS002G023082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge8 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (-17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P05AtanH5_exact : hsum (-q11EdgeS002G023082P05AtanDown ^ 2) 5 1 = q11EdgeS002G023082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge8 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (-17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17253162487752251051601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH6)) = q11EdgeS002G023082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P05AtanDown ^ 2) 5 0 q11EdgeS002G023082P05AtanH6 q11EdgeS002G023082P05AtanH5 q11EdgeS002G023082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7f882b29b437446 : q11EdgeS002G023082P05AtanH4 = N3.frac (13142905553371150662303527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanH4_exact : hsum (-q11EdgeS002G023082P05AtanDown ^ 2) 4 2 = q11EdgeS002G023082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge8 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (-17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P05AtanH4 = N3.frac (13142905553371150662303527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7f882b29b437446
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17253162487752251051601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17253162487752251051601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH5) = N3.frac (-17253162487752251051601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17253162487752251051601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13142905553371150662303527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH5)) = N3.frac (13142905553371150662303527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13142905553371150662303527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13142905553371150662303527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH5)) = q11EdgeS002G023082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P05AtanDown ^ 2) 4 1 q11EdgeS002G023082P05AtanH5 q11EdgeS002G023082P05AtanH4 q11EdgeS002G023082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3de160c562371572 : q11EdgeS002G023082P05AtanH3 = N3.frac (15900151700027214639948369224798673861359301408615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanH3_exact : hsum (-q11EdgeS002G023082P05AtanDown ^ 2) 3 3 = q11EdgeS002G023082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge8 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (-17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P05AtanH3 = N3.frac (15900151700027214639948369224798673861359301408615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3de160c562371572
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P05AtanH4 = N3.frac (13142905553371150662303527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7f882b29b437446
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17253162487752251051601 : Int) * (13142905553371150662303527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25195187230388208613166276440062764979422366303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH4) = N3.frac (-25195187230388208613166276440062764979422366303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25195187230388208613166276440062764979422366303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15900151700027214639948369224798673861359301408615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH4)) = N3.frac (15900151700027214639948369224798673861359301408615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15900151700027214639948369224798673861359301408615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15900151700027214639948369224798673861359301408615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH4)) = q11EdgeS002G023082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P05AtanDown ^ 2) 3 2 q11EdgeS002G023082P05AtanH4 q11EdgeS002G023082P05AtanH3 q11EdgeS002G023082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9218c274d426be9e : q11EdgeS002G023082P05AtanH2 = N3.frac (134675584483633194766203830979008016452087002232065858063416485727777009677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanH2_exact : hsum (-q11EdgeS002G023082P05AtanDown ^ 2) 2 4 = q11EdgeS002G023082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge8 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (-17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P05AtanH2 = N3.frac (134675584483633194766203830979008016452087002232065858063416485727777009677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9218c274d426be9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P05AtanH3 = N3.frac (15900151700027214639948369224798673861359301408615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3de160c562371572
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17253162487752251051601 : Int) * (15900151700027214639948369224798673861359301408615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-274327900860479722342015315639341853325851565471360342389438354350942615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH3) = N3.frac (-274327900860479722342015315639341853325851565471360342389438354350942615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-274327900860479722342015315639341853325851565471360342389438354350942615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134675584483633194766203830979008016452087002232065858063416485727777009677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH3)) = N3.frac (134675584483633194766203830979008016452087002232065858063416485727777009677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134675584483633194766203830979008016452087002232065858063416485727777009677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134675584483633194766203830979008016452087002232065858063416485727777009677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH3)) = q11EdgeS002G023082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P05AtanDown ^ 2) 2 3 q11EdgeS002G023082P05AtanH3 q11EdgeS002G023082P05AtanH2 q11EdgeS002G023082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e354c55b73e33f8 : q11EdgeS002G023082P05AtanH1 = N3.frac (815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanH1_exact : hsum (-q11EdgeS002G023082P05AtanDown ^ 2) 1 5 = q11EdgeS002G023082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge8 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (-17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P05AtanH1 = N3.frac (815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e354c55b73e33f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P05AtanH2 = N3.frac (134675584483633194766203830979008016452087002232065858063416485727777009677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9218c274d426be9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17253162487752251051601 : Int) * (134675584483633194766203830979008016452087002232065858063416485727777009677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2323579742229129351461025061378737675112099941502455487313418954586746653995812450044554403342877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH2) = N3.frac (-2323579742229129351461025061378737675112099941502455487313418954586746653995812450044554403342877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2323579742229129351461025061378737675112099941502455487313418954586746653995812450044554403342877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH2)) = N3.frac (815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH2)) = q11EdgeS002G023082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P05AtanDown ^ 2) 1 4 q11EdgeS002G023082P05AtanH2 q11EdgeS002G023082P05AtanH1 q11EdgeS002G023082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e6118571b6133e3 : q11EdgeS002G023082P05AtanH0 = N3.frac (989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanH0_exact : hsum (-q11EdgeS002G023082P05AtanDown ^ 2) 0 6 = q11EdgeS002G023082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge8 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (-17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P05AtanH0 = N3.frac (989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e6118571b6133e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P05AtanH1 = N3.frac (815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e354c55b73e33f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17253162487752251051601 : Int) * (815384269602862993667700281691141351096704941282803949967670762147794354463559174408706740260553129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4689319097805127954805250676419929139935203670098814338161214761852040675666426534980297624809889621288229893009393669843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH1) = N3.frac (-4689319097805127954805250676419929139935203670098814338161214761852040675666426534980297624809889621288229893009393669843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4689319097805127954805250676419929139935203670098814338161214761852040675666426534980297624809889621288229893009393669843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH1)) = N3.frac (989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P05AtanDown ^ 2)) * q11EdgeS002G023082P05AtanH1)) = q11EdgeS002G023082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P05AtanDown ^ 2) 0 5 q11EdgeS002G023082P05AtanH1 q11EdgeS002G023082P05AtanH0 q11EdgeS002G023082P05AtanH1_exact hBridge33
theorem q11EdgeS002G023082P05AtanP0_exact : (q11EdgeS002G023082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7e559206c763fc7 : q11EdgeS002G023082P05AtanP1 = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanP1_exact : (q11EdgeS002G023082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P05AtanP1 = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7e559206c763fc7
  have hBridge2 : q11EdgeS002G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge10 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17253162487752251051601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P05AtanP0 * (q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17253162487752251051601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17253162487752251051601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P05AtanP0 * (q11EdgeS002G023082P05AtanDown ^ 2)) = q11EdgeS002G023082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05AtanDown ^ 2) 0 q11EdgeS002G023082P05AtanP0 q11EdgeS002G023082P05AtanP1 q11EdgeS002G023082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f6889c036e64a67 : q11EdgeS002G023082P05AtanP2 = N3.frac (297671615828781444418143230628008810364663201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanP2_exact : (q11EdgeS002G023082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P05AtanP2 = N3.frac (297671615828781444418143230628008810364663201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f6889c036e64a67
  have hBridge2 : q11EdgeS002G023082P05AtanP1 = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7e559206c763fc7
  have hBridge3 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge10 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17253162487752251051601 : Int) * (17253162487752251051601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (297671615828781444418143230628008810364663201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P05AtanP1 * (q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (297671615828781444418143230628008810364663201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (297671615828781444418143230628008810364663201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (297671615828781444418143230628008810364663201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P05AtanP1 * (q11EdgeS002G023082P05AtanDown ^ 2)) = q11EdgeS002G023082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05AtanDown ^ 2) 1 q11EdgeS002G023082P05AtanP1 q11EdgeS002G023082P05AtanP2 q11EdgeS002G023082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce27c589b4e0a973 : q11EdgeS002G023082P05AtanP3 = N3.frac (5135776755885731217795754047590095035292863029124051768242436834801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanP3_exact : (q11EdgeS002G023082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P05AtanP3 = N3.frac (5135776755885731217795754047590095035292863029124051768242436834801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce27c589b4e0a973
  have hBridge2 : q11EdgeS002G023082P05AtanP2 = N3.frac (297671615828781444418143230628008810364663201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f6889c036e64a67
  have hBridge3 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge10 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (297671615828781444418143230628008810364663201 : Int) * (17253162487752251051601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5135776755885731217795754047590095035292863029124051768242436834801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P05AtanP2 * (q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (5135776755885731217795754047590095035292863029124051768242436834801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5135776755885731217795754047590095035292863029124051768242436834801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5135776755885731217795754047590095035292863029124051768242436834801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P05AtanP2 * (q11EdgeS002G023082P05AtanDown ^ 2)) = q11EdgeS002G023082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05AtanDown ^ 2) 2 q11EdgeS002G023082P05AtanP2 q11EdgeS002G023082P05AtanP3 q11EdgeS002G023082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d73fa2d1069e923e : q11EdgeS002G023082P05AtanP4 = N3.frac (88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanP4_exact : (q11EdgeS002G023082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P05AtanP4 = N3.frac (88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d73fa2d1069e923e
  have hBridge2 : q11EdgeS002G023082P05AtanP3 = N3.frac (5135776755885731217795754047590095035292863029124051768242436834801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce27c589b4e0a973
  have hBridge3 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge10 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5135776755885731217795754047590095035292863029124051768242436834801 : Int) * (17253162487752251051601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P05AtanP3 * (q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P05AtanP3 * (q11EdgeS002G023082P05AtanDown ^ 2)) = q11EdgeS002G023082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05AtanDown ^ 2) 3 q11EdgeS002G023082P05AtanP3 q11EdgeS002G023082P05AtanP4 q11EdgeS002G023082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9cff78f2d94ac0e5 : q11EdgeS002G023082P05AtanP5 = N3.frac (1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanP5_exact : (q11EdgeS002G023082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P05AtanP5 = N3.frac (1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9cff78f2d94ac0e5
  have hBridge2 : q11EdgeS002G023082P05AtanP4 = N3.frac (88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d73fa2d1069e923e
  have hBridge3 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge10 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88608390870117647770841544136537530763212166663002863859955051352197965954580870163566401 : Int) * (17253162487752251051601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P05AtanP4 * (q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P05AtanP4 * (q11EdgeS002G023082P05AtanDown ^ 2)) = q11EdgeS002G023082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05AtanDown ^ 2) 4 q11EdgeS002G023082P05AtanP4 q11EdgeS002G023082P05AtanP5 q11EdgeS002G023082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f6f4e256d3ee2d5 : q11EdgeS002G023082P05AtanP6 = N3.frac (26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanP6_exact : (q11EdgeS002G023082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P05AtanP6 = N3.frac (26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f6f4e256d3ee2d5
  have hBridge2 : q11EdgeS002G023082P05AtanP5 = N3.frac (1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9cff78f2d94ac0e5
  have hBridge3 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131351294199 : Int) * (131351294199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17253162487752251051601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P05AtanDown ^ 2) = (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanDown) := pow_two q11EdgeS002G023082P05AtanDown
  have hBridge10 : (q11EdgeS002G023082P05AtanDown ^ 2) = N3.frac (17253162487752251051601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1528774965460402845009280949659868196872909646535743222019066092815026396577560691825928039250539757028840858001 : Int) * (17253162487752251051601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P05AtanP5 * (q11EdgeS002G023082P05AtanDown ^ 2)) = N3.frac (26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P05AtanP5 * (q11EdgeS002G023082P05AtanDown ^ 2)) = q11EdgeS002G023082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P05AtanDown ^ 2) 5 q11EdgeS002G023082P05AtanP5 q11EdgeS002G023082P05AtanP6 q11EdgeS002G023082P05AtanP5_exact hBridge19
def q11EdgeS002G023082P05AtanSeries : QI := ⟨((2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Rat) / (5005 * 2 ^ 520)), ((2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G023082P05AtanShifted : QI := ⟨((2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Rat) / (5005 * 2 ^ 520)), ((2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G023082P05AtanPositive : QI := ⟨((475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173 : Rat) / (95462799072265625 * 2 ^ 520)), ((475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G023082P05AtanValue : QI := ⟨((1596377094513 : Rat) / 1099511627776), ((1596377094515 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7f36a1a9835e8e63 : q11EdgeS002G023082P05AtanSeries.lo = N3.frac (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f850b0a64cb27c2b : q11EdgeS002G023082P05AtanSeries.hi = N3.frac (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanSeries_exact : atser q11EdgeS002G023082P05AtanRatio = q11EdgeS002G023082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P05AtanRatio q11EdgeS002G023082P05AtanDown q11EdgeS002G023082P05AtanUp q11EdgeS002G023082P05AtanH0 q11EdgeS002G023082P05AtanP6 q11EdgeS002G023082P05AtanSeries
    q11EdgeS002G023082P05AtanDown_exact q11EdgeS002G023082P05AtanUp_exact q11EdgeS002G023082P05AtanH0_exact q11EdgeS002G023082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P05AtanDown = N3.frac (131351294199) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082P05AtanUp = N3.frac (16418911775) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G023082P05AtanH0 = N3.frac (989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e6118571b6133e3
  have hBridge7 : q11EdgeS002G023082P05AtanP6 = N3.frac (26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f6f4e256d3ee2d5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (131351294199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131351294199 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (131351294199 : Int) * (989476883965654679062723630544739642477001526569152238101642637506297293800817433397433163388043175481534491316498391279917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (129969069288882493561208737169911479410854704607756830744908159344251967553188709600874331535622094741589220460879191015518594027301483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanH0) = N3.frac (129969069288882493561208737169911479410854704607756830744908159344251967553188709600874331535622094741589220460879191015518594027301483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (131351294199 : Int) * (26376202886296165624851071740798697192638507214515616444159033556727824142138781191376912878544331582836062204487551575204327364709601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3464548385170400596435443789786104746186175938190024738836575471853269784663205841355836605406068452600906945408308884987849477219877171150904599 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanP6) = N3.frac (3464548385170400596435443789786104746186175938190024738836575471853269784663205841355836605406068452600906945408308884987849477219877171150904599) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3464548385170400596435443789786104746186175938190024738836575471853269784663205841355836605406068452600906945408308884987849477219877171150904599 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3464548385170400596435443789786104746186175938190024738836575471853269784663205841355836605406068452600906945408308884987849477219877171150904599 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanP6) / (13 : Rat)) = N3.frac (3464548385170400596435443789786104746186175938190024738836575471853269784663205841355836605406068452600906945408308884987849477219877171150904599) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((129969069288882493561208737169911479410854704607756830744908159344251967553188709600874331535622094741589220460879191015518594027301483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3464548385170400596435443789786104746186175938190024738836575471853269784663205841355836605406068452600906945408308884987849477219877171150904599 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanH0) - ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanP6) / (13 : Rat))) = N3.frac (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((129969069288882493561208737169911479410854704607756830744908159344251967553188709600874331535622094741589220460879191015518594027301483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3464548385170400596435443789786104746186175938190024738836575471853269784663205841355836605406068452600906945408308884987849477219877171150904599 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2042598526991300224057118568371325420552843855180886736380676343330816075265009663848676987160429141761140469526109011274732168711008816994508687525046121037719 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanH0) + ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanP6) / (13 : Rat))) = N3.frac (2042598526991300224057118568371325420552843855180886736380676343330816075265009663848676987160429141761140469526109011274732168711008816994508687525046121037719) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16418911775 : Int) * 1099511627776 - (131351294199 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G023082P05AtanUp - q11EdgeS002G023082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2042598526991300224057118568371325420552843855180886736380676343330816075265009663848676987160429141761140469526109011274732168711008816994508687525046121037719 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanH0) + ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P05AtanUp - q11EdgeS002G023082P05AtanDown)) = N3.frac (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082P05AtanSeries.lo = N3.frac (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f36a1a9835e8e63
  have hBridge52 : q11EdgeS002G023082P05AtanSeries.hi = N3.frac (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f850b0a64cb27c2b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanH0) - ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanP6) / (13 : Rat))) = q11EdgeS002G023082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanH0) + ((q11EdgeS002G023082P05AtanDown * q11EdgeS002G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P05AtanUp - q11EdgeS002G023082P05AtanDown)) = q11EdgeS002G023082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_02b1c56f5c949df2 : q11EdgeS002G023082P05AtanShifted.lo = N3.frac (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce1c8444641dc966 : q11EdgeS002G023082P05AtanShifted.hi = N3.frac (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanShifted_exact : atanS q11EdgeS002G023082P05AtanReduced = q11EdgeS002G023082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P05AtanReduced q11EdgeS002G023082P05AtanRatio q11EdgeS002G023082P05AtanIndex q11EdgeS002G023082P05AtanSeries q11EdgeS002G023082P05AtanShifted
    q11EdgeS002G023082P05AtanIndex_exact q11EdgeS002G023082P05AtanRatio_exact q11EdgeS002G023082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P05AtanSeries.lo = N3.frac (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f36a1a9835e8e63
  have hBridge5 : q11EdgeS002G023082P05AtanSeries.hi = N3.frac (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f850b0a64cb27c2b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082P05AtanSeries.lo) = N3.frac (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082P05AtanSeries.hi) = N3.frac (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082P05AtanShifted.lo = N3.frac (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02b1c56f5c949df2
  have hBridge17 : q11EdgeS002G023082P05AtanShifted.hi = N3.frac (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce1c8444641dc966
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082P05AtanSeries.lo) = q11EdgeS002G023082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082P05AtanSeries.hi) = q11EdgeS002G023082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c16915b231ea5111 : q11EdgeS002G023082P05AtanPositive.lo = N3.frac (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0f61a1d3d558cb4 : q11EdgeS002G023082P05AtanPositive.hi = N3.frac (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P05AtanPositive_exact : atanP q11EdgeS002G023082P05AtanMagnitude = q11EdgeS002G023082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P05AtanMagnitude q11EdgeS002G023082P05AtanReduced q11EdgeS002G023082P05AtanShifted q11EdgeS002G023082P05AtanPositive
    q11EdgeS002G023082P05AtanReduced_exact q11EdgeS002G023082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P05AtanMagnitude = N3.frac (293252349239480588609) (35032895175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35032895175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35032895174999999999 rfl
  have hInt7 : (1 : Int) * 35032895175000000000 < (293252349239480588609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258219454064480588608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P05AtanShifted.lo = N3.frac (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02b1c56f5c949df2
  have hBridge24 : q11EdgeS002G023082P05AtanShifted.hi = N3.frac (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce1c8444641dc966
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2042598527006924575551450109489390314687958652541158470084714523940866155847934649401469914089131273806973246841763945064994808858600534112783525393004103368599 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P05AtanShifted.hi) = N3.frac (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2042598526988632521800537359912070128834708554526323380908270024281911912151682646114486318662585147574977796817606312926767770869568172897049382103259924496489 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P05AtanShifted.lo) = N3.frac (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P05AtanPositive.lo = N3.frac (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c16915b231ea5111
  have hBridge46 : q11EdgeS002G023082P05AtanPositive.hi = N3.frac (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0f61a1d3d558cb4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P05AtanShifted.hi) = q11EdgeS002G023082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P05AtanShifted.lo) = q11EdgeS002G023082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P05AtanValue_exact : atanI q11EdgeS002G023082P05AtanArgument = q11EdgeS002G023082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P05AtanArgument q11EdgeS002G023082P05AtanMagnitude q11EdgeS002G023082P05AtanPositive q11EdgeS002G023082P05AtanValue
    q11EdgeS002G023082P05AtanMagnitude_exact q11EdgeS002G023082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P05AtanArgument = N3.frac (293252349239480588609) (35032895175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35032895175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35032895174999999999 rfl
  have hInt7 : (0 : Int) * 35032895175000000000 ≤ (293252349239480588609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293252349239480588609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P05AtanPositive.lo = N3.frac (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c16915b231ea5111
  have hBridge10 : q11EdgeS002G023082P05AtanPositive.hi = N3.frac (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0f61a1d3d558cb4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1596377094513 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51497934252489843411038292522380221908257132798141731068361917989913953680549503231237204238574223100494841220487822770858632060718822839240785731576559608901416527748661248 rfl
  have hInt13 : (475737702220407314530415650545589378550933714019233729029496429643128430362346151894980508328228821924977148211583821100993796070038764974214640128931351781176667599001031173 : Int) * 1099511627776 < ((1596377094513 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 276168465597913957777281996130062453228628736010769054358915547956509039339558419712578132003248783030308915860680940337164015319524305005397399880119977991098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P05AtanPositive.lo) = N3.frac (1596377094513) 1099511627776 := root129_rdn_cert (1596377094513 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1596377094515 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107443707281792871573575659572428660768912769646247025296923972697856303907263558748006228469312327776311248881618484008249694970801185406958359815391338687319828135344603135 rfl
  have hInt17 : (475737702220756207769185344498144165994322865244578215682014288317215904281857951274711547461468745356071870530765913429206161374705632525101245051504262726645853094930607611 : Int) * 1099511627776 ≤ (1596377094515 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 220222692568610929614744629080014014367973099162663760130353493248566689112844364195809107772510678354492508199550279099772952409441942437679825796305198912680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G023082P05AtanPositive.hi) = N3.frac (1596377094515) 1099511627776 := root129_rup_cert (1596377094515 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P05AtanValue.lo = N3.frac (1596377094513) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G023082P05AtanValue.hi = N3.frac (1596377094515) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596377094513 : Int) * 1099511627776 = (1596377094513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P05AtanPositive.lo) = q11EdgeS002G023082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596377094515 : Int) * 1099511627776 = (1596377094515 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P05AtanPositive.hi) = q11EdgeS002G023082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P05 : EV := ⟨⟨((-672840336051 : Rat) / 1099511627776), ((-42052521003 : Rat) / 68719476736)⟩, ⟨((464778711487 : Rat) / 1099511627776), ((7262167367 : Rat) / 17179869184)⟩, ⟨((1596377094513 : Rat) / 1099511627776), ((1596377094515 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G023082P05AtU_exact : edge q11EdgeS002G023082P05U q11EdgeS002G023082Y = q11EdgeS002G023082P05 := by
  refine q11Edge082_exact q11EdgeS002G023082P05U q11EdgeS002G023082Y q11EdgeS002G023082P05LogArgument q11EdgeS002G023082P05AtanArgument q11EdgeS002G023082P05LogValue q11EdgeS002G023082P05AtanValue q11EdgeS002G023082P05
    q11EdgeS002G023082P05LogArgument_exact q11EdgeS002G023082P05AtanArgument_exact q11EdgeS002G023082P05LogValue_exact q11EdgeS002G023082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P05U = N3.frac (3812280540113247651917) (2515820776323402602500) := rfl
  have hBridge5 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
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
  have hInt17 : 0 < (2515820776323402602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2515820776323402602499 rfl
  have hInt18 : (0 : Int) * 2515820776323402602500 ≤ (3812280540113247651917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3812280540113247651917 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P05LogValue.lo = N3.frac (464778711487) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G023082P05LogValue.hi = N3.frac (7262167367) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (464778711487 : Int) * (1099511627776 : Int) = (464778711487 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.lo) = N3.frac (464778711487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (7262167367 : Int) * (17179869184 : Int) = (7262167367 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.hi) = N3.frac (7262167367) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P05AtanValue.lo = N3.frac (1596377094513) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G023082P05AtanValue.hi = N3.frac (1596377094515) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((464778711487 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-634732916289 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.lo) - (1 : Rat)) = N3.frac (-634732916289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3812280540113247651917 : Int) * (-634732916289 : Int) * (2766174196968024396077769687040000 : Int) = (-2419779944937885728424158971376013 : Int) * 2515820776323402602500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2419779944937885728424158971376013) (2766174196968024396077769687040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (1596377094513 : Int) * (8644294365525076237743030272 : Int) = (2271982026106202989912734375 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P05AtanValue.lo) = N3.frac (2271982026106202989912734375) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2419779944937885728424158971376013 : Int) * 8644294365525076237743030272 + (2271982026106202989912734375 : Int) * 2766174196968024396077769687040000) * (2766174196968024396077769687040000 : Int) = (-1692745696583900771652083971376013 : Int) * 2766174196968024396077769687040000 * 8644294365525076237743030272 := rfl
  have hBridge57 : ((q11EdgeS002G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P05AtanValue.lo)) = N3.frac (-1692745696583900771652083971376013) (2766174196968024396077769687040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((7262167367 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-9917701817 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.hi) - (1 : Rat)) = N3.frac (-9917701817) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43221471827625381188715151360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3812280540113247651917 : Int) * (-9917701817 : Int) * (43221471827625381188715151360000 : Int) = (-37809061639594897623188214433189 : Int) * 2515820776323402602500 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS002G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.hi) - (1 : Rat))) = N3.frac (-37809061639594897623188214433189) (43221471827625381188715151360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (1596377094515 : Int) * (8644294365525076237743030272 : Int) = (2271982026109049412645703125 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P05AtanValue.hi) = N3.frac (2271982026109049412645703125) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43221471827625381188715151360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43221471827625381188715151360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-37809061639594897623188214433189 : Int) * 8644294365525076237743030272 + (2271982026109049412645703125 : Int) * 43221471827625381188715151360000) * (43221471827625381188715151360000 : Int) = (-26449151509049650559959698808189 : Int) * 43221471827625381188715151360000 * 8644294365525076237743030272 := rfl
  have hBridge77 : ((q11EdgeS002G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P05AtanValue.hi)) = N3.frac (-26449151509049650559959698808189) (43221471827625381188715151360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2766174196968024396077769687040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-672840336051 : Int) * 2766174196968024396077769687040000 ≤ (-1692745696583900771652083971376013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1786859963687558448296055288102912 rfl
  have hInt80 : (-1692745696583900771652083971376013 : Int) * 1099511627776 < ((-672840336051 : Int)+1) * 2766174196968024396077769687040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979314233280465947781714398937087 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P05AtanValue.lo))) = N3.frac (-672840336051) 1099511627776 := root129_rdn_cert (-672840336051 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43221471827625381188715151360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-672840336048 : Int)-1) * 43221471827625381188715151360000 < (-26449151509049650559959698808189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22619598711547202049724787982335 rfl
  have hInt84 : (-26449151509049650559959698808189 : Int) * 1099511627776 ≤ (-672840336048 : Int) * 43221471827625381188715151360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20601873116078179138990363377664 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P05AtanValue.hi))) = N3.frac (-672840336048) 1099511627776 := root129_rup_cert (-672840336048 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P05.g.lo = N3.frac (-672840336051) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-672840336051 : Int) * 1099511627776 = (-672840336051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P05AtanValue.lo))) = q11EdgeS002G023082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P05.g.hi = N3.frac (-42052521003) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-672840336048 : Int) * 68719476736 = (-42052521003 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P05AtanValue.hi))) = q11EdgeS002G023082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P05.l.lo = N3.frac (464778711487) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (464778711487 : Int) * 1099511627776 = (464778711487 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.lo) = q11EdgeS002G023082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P05.l.hi = N3.frac (7262167367) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (7262167367 : Int) * 17179869184 = (7262167367 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P05LogValue.hi) = q11EdgeS002G023082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P05.a.lo = N3.frac (1596377094513) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1596377094513 : Int) * 1099511627776 = (1596377094513 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G023082P05AtanValue.lo = q11EdgeS002G023082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P05.a.hi = N3.frac (1596377094515) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1596377094515 : Int) * 1099511627776 = (1596377094515 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G023082P05AtanValue.hi = q11EdgeS002G023082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P05_exact : edge (q11EdgeS002G023082X - pinnedEdge 5) q11EdgeS002G023082Y = q11EdgeS002G023082P05 := by
  rw [q11EdgeS002G023082P05U_exact]
  exact q11EdgeS002G023082P05AtU_exact

end Li2Lean.P0.Q11Data
end
