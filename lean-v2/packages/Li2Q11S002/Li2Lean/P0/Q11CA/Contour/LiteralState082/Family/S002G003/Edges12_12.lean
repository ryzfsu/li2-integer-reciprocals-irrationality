/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082F03U : Rat := ((7400221475566227845349 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082F03LogArgument : Rat := ((54796978085957202853260536312398571060931801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082F03AtanArgument : Rat := ((2466740491855409281783 : Rat) / 61192046075000000000)
theorem q11EdgeS002G003082F03U_exact : q11EdgeS002G003082X + frequencyEdge 3 = q11EdgeS002G003082F03U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 2 + (7 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (7400221475566227845349 : Int) * 1255141045903107005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G003082X + frequencyEdge 3) = N3.frac (7400221475566227845349) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082F03U = N3.frac (7400221475566227845349) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7400221475566227845349 : Int) * 1255141045903107005000 = (7400221475566227845349 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X + frequencyEdge 3) = q11EdgeS002G003082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082F03LogArgument_exact : q11EdgeS002G003082F03U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082F03LogArgument := by
  have hBridge1 : q11EdgeS002G003082F03U = N3.frac (7400221475566227845349) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7400221475566227845349 : Int) * (7400221475566227845349 : Int) * (1575379045110745365820642712480070025000000 : Int) = (54763277887431598547109911312398571060931801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082F03U * q11EdgeS002G003082F03U) = N3.frac (54763277887431598547109911312398571060931801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03U ^ 2) = (q11EdgeS002G003082F03U * q11EdgeS002G003082F03U) := pow_two q11EdgeS002G003082F03U
  have hBridge8 : (q11EdgeS002G003082F03U ^ 2) = N3.frac (54763277887431598547109911312398571060931801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54763277887431598547109911312398571060931801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (54796978085957202853260536312398571060931801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082F03U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (54796978085957202853260536312398571060931801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082F03LogArgument = N3.frac (54796978085957202853260536312398571060931801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54796978085957202853260536312398571060931801 : Int) * 1575379045110745365820642712480070025000000 = (54796978085957202853260536312398571060931801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082F03U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082F03AtanArgument_exact : q11EdgeS002G003082F03U / q11EdgeS002G003082Y = q11EdgeS002G003082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G003082F03U = N3.frac (7400221475566227845349) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7400221475566227845349 : Int) * 251028209180621401 * (61192046075000000000 : Int) = (2466740491855409281783 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082F03U / q11EdgeS002G003082Y) = N3.frac (2466740491855409281783) (61192046075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082F03AtanArgument = N3.frac (2466740491855409281783) (61192046075000000000) := rfl
  have hInt10 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2466740491855409281783 : Int) * 61192046075000000000 = (2466740491855409281783 : Int) * 61192046075000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082F03U / q11EdgeS002G003082Y) = q11EdgeS002G003082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082F03LogK : Int := 5
def q11EdgeS002G003082F03LogDown : Rat := ((1195147184567 : Rat) / 1099511627776)
def q11EdgeS002G003082F03LogUp : Rat := ((149393398071 : Rat) / 137438953472)
def q11EdgeS002G003082F03LogY : Rat := ((95635556791 : Rat) / 2294658812343)
theorem q11EdgeS002G003082F03LogK_exact : logRed q11EdgeS002G003082F03LogArgument = q11EdgeS002G003082F03LogK := by
  have hBridge1 : q11EdgeS002G003082F03LogArgument = N3.frac (54796978085957202853260536312398571060931801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (128187594597166208929631738898591458308201 : Int) * 54796978085957202853260536312398571060931801 + (-4458795382503448088815880623951727321025044 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082F03LogArgument.num = (54796978085957202853260536312398571060931801 : Int) ∧ q11EdgeS002G003082F03LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (128187594597166208929631738898591458308201) (-4458795382503448088815880623951727321025044) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54796978085957202853260536312398571060931801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54796978085957202853260536312398571060931801 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54796978085957202853260536312398571060931801 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50412129443543851706260566799362240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54796978085957202853260536312398571060931801 : Int) * 1 * (50412129443543851706260566799362240800000000 : Int) = (54796978085957202853260536312398571060931801 : Int) * 1575379045110745365820642712480070025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082F03LogArgument / pow2z (5 : Int)) = N3.frac (54796978085957202853260536312398571060931801) (50412129443543851706260566799362240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50412129443543851706260566799362240800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50412129443543851706260566799362240799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54796978085957202853260536312398571060931801 : Int) * 3 ≤ (4 : Int) * 50412129443543851706260566799362240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37257583516303798265260658260253250017204597 rfl
  have hBridge42 : (q11EdgeS002G003082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50412129443543851706260566799362240800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50412129443543851706260566799362240799999999 rfl
  have hInt45 : (2 : Int) * 50412129443543851706260566799362240800000000 ≤ (54796978085957202853260536312398571060931801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63566675370783905147260475338471231582795403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G003082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G003082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54796978085957202853260536312398571060931801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G003082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G003082F03LogDown_exact : rdn (q11EdgeS002G003082F03LogArgument / pow2z q11EdgeS002G003082F03LogK) = q11EdgeS002G003082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogArgument = N3.frac (54796978085957202853260536312398571060931801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50412129443543851706260566799362240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54796978085957202853260536312398571060931801 : Int) * 1 * (50412129443543851706260566799362240800000000 : Int) = (54796978085957202853260536312398571060931801 : Int) * 1575379045110745365820642712480070025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F03LogArgument / pow2z q11EdgeS002G003082F03LogK) = N3.frac (54796978085957202853260536312398571060931801) (50412129443543851706260566799362240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50412129443543851706260566799362240800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195147184567 : Int) * 50412129443543851706260566799362240800000000 ≤ (54796978085957202853260536312398571060931801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18006214520048451916692854813234063233304576 rfl
  have hInt18 : (54796978085957202853260536312398571060931801 : Int) * 1099511627776 < ((1195147184567 : Int)+1) * 50412129443543851706260566799362240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32405914923495399789567711986128177566695423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082F03LogArgument / pow2z q11EdgeS002G003082F03LogK)) = N3.frac (1195147184567) 1099511627776 := root129_rdn_cert (1195147184567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F03LogDown = N3.frac (1195147184567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195147184567 : Int) * 1099511627776 = (1195147184567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082F03LogArgument / pow2z q11EdgeS002G003082F03LogK)) = q11EdgeS002G003082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F03LogUp_exact : rup (q11EdgeS002G003082F03LogArgument / pow2z q11EdgeS002G003082F03LogK) = q11EdgeS002G003082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogArgument = N3.frac (54796978085957202853260536312398571060931801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50412129443543851706260566799362240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54796978085957202853260536312398571060931801 : Int) * 1 * (50412129443543851706260566799362240800000000 : Int) = (54796978085957202853260536312398571060931801 : Int) * 1575379045110745365820642712480070025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F03LogArgument / pow2z q11EdgeS002G003082F03LogK) = N3.frac (54796978085957202853260536312398571060931801) (50412129443543851706260566799362240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50412129443543851706260566799362240800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195147184568 : Int)-1) * 50412129443543851706260566799362240800000000 < (54796978085957202853260536312398571060931801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18006214520048451916692854813234063233304575 rfl
  have hInt18 : (54796978085957202853260536312398571060931801 : Int) * 1099511627776 ≤ (1195147184568 : Int) * 50412129443543851706260566799362240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32405914923495399789567711986128177566695424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082F03LogArgument / pow2z q11EdgeS002G003082F03LogK)) = N3.frac (1195147184568) 1099511627776 := root129_rup_cert (1195147184568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F03LogUp = N3.frac (149393398071) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195147184568 : Int) * 137438953472 = (149393398071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082F03LogArgument / pow2z q11EdgeS002G003082F03LogK)) = q11EdgeS002G003082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F03LogY_exact : logCoordinate q11EdgeS002G003082F03LogDown = q11EdgeS002G003082F03LogY := by
  have hBridge1 : q11EdgeS002G003082F03LogDown = N3.frac (1195147184567) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1195147184567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (95635556791 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082F03LogDown - (1 : Rat)) = N3.frac (95635556791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1195147184567 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2294658812343 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082F03LogDown + (1 : Rat)) = N3.frac (2294658812343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95635556791 : Int) * 1099511627776 * (2294658812343 : Int) = (95635556791 : Int) * 1099511627776 * (2294658812343 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082F03LogDown - (1 : Rat)) / (q11EdgeS002G003082F03LogDown + (1 : Rat))) = N3.frac (95635556791) (2294658812343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082F03LogDown = ((q11EdgeS002G003082F03LogDown - (1 : Rat)) / (q11EdgeS002G003082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082F03LogDown = N3.frac (95635556791) (2294658812343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt23 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95635556791 : Int) * 2294658812343 = (95635556791 : Int) * 2294658812343 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082F03LogDown = q11EdgeS002G003082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082F03LogH0 : Rat := ((519723466380089790505611406022284868708044487259889845748154254220690364786361762988679822803617336102796459603939749210358596 : Rat) / 519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955)
def q11EdgeS002G003082F03LogH1 : Rat := ((32916688216461197994223754201880769332554918772311833566217619131379760932184621467113364426574395161 : Rat) / 98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795)
def q11EdgeS002G003082F03LogH2 : Rat := ((3751607761955451988707636236973971159862299792505646774470300779535325674016 : Rat) / 18734762728000141524950552254275062555936728514272672723359167848026073160955)
def q11EdgeS002G003082F03LogH3 : Rat := ((101796087025624840912059222290234064728315797811165 : Rat) / 711609851923693814823054628065327521052701598462159)
def q11EdgeS002G003082F03LogH4 : Rat := ((2148235746414880794689084 : Rat) / 19306683238565753393548713)
def q11EdgeS002G003082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F03LogP1 : Rat := ((9146159722724586217681 : Rat) / 5265459065063387289149649)
def q11EdgeS002G003082F03LogP2 : Rat := ((83652237673589479843065598076217257517017761 : Rat) / 27725059165858200577521608885662111209845516823201)
def q11EdgeS002G003082F03LogP3 : Rat := ((765096726925968342200035709994738057989465987801097106933889232241 : Rat) / 145985164114286817077536770812532954981325157254072774467733775439164206449)
def q11EdgeS002G003082F03LogP4 : Rat := ((6997696867798703070800479788888615831331974775766268110291256051587556394710519189453121 : Rat) / 768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401)
def q11EdgeS002G003082F03LogP5 : Rat := ((64002053244096491535909505485956640864090940820657716131647918096359371027411414163732802311781968812250832401 : Rat) / 4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249)
def q11EdgeS002G003082F03LogP6 : Rat := ((585373001552829770851207288356801564279932281344660967213445018660635537763183144496265441235395272067873733151803087187684433882081 : Rat) / 21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601)
theorem q11EdgeS002G003082F03LogH6_exact : hsum (q11EdgeS002G003082F03LogY ^ 2) 6 0 = q11EdgeS002G003082F03LogH6 := by
  have hBridge1 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt2 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge6 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge8 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082F03LogH5_exact : hsum (q11EdgeS002G003082F03LogY ^ 2) 5 1 = q11EdgeS002G003082F03LogH5 := by
  have hBridge1 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt2 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge6 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge8 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9146159722724586217681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5265459065063387289149649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH6)) = q11EdgeS002G003082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 5 0 q11EdgeS002G003082F03LogH6 q11EdgeS002G003082F03LogH5 q11EdgeS002G003082F03LogH6_exact hBridge32
theorem q11EdgeS002G003082F03LogH4_exact : hsum (q11EdgeS002G003082F03LogY ^ 2) 4 2 = q11EdgeS002G003082F03LogH4 := by
  have hBridge1 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt2 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge6 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge8 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogH4 = N3.frac (2148235746414880794689084) (19306683238565753393548713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57920049715697260180646139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9146159722724586217681 : Int) * (1 : Int) * (57920049715697260180646139 : Int) = (9146159722724586217681 : Int) * 5265459065063387289149649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH5) = N3.frac (9146159722724586217681) (57920049715697260180646139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57920049715697260180646139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19306683238565753393548713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57920049715697260180646139 + (9146159722724586217681 : Int) * 9) * (19306683238565753393548713 : Int) = (2148235746414880794689084 : Int) * 9 * 57920049715697260180646139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH5)) = N3.frac (2148235746414880794689084) (19306683238565753393548713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19306683238565753393548713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19306683238565753393548713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2148235746414880794689084 : Int) * 19306683238565753393548713 = (2148235746414880794689084 : Int) * 19306683238565753393548713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH5)) = q11EdgeS002G003082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 4 1 q11EdgeS002G003082F03LogH5 q11EdgeS002G003082F03LogH4 q11EdgeS002G003082F03LogH5_exact hBridge32
theorem q11EdgeS002G003082F03LogH3_exact : hsum (q11EdgeS002G003082F03LogY ^ 2) 3 3 = q11EdgeS002G003082F03LogH3 := by
  have hBridge1 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt2 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge6 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge8 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogH3 = N3.frac (101796087025624840912059222290234064728315797811165) (711609851923693814823054628065327521052701598462159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F03LogH4 = N3.frac (2148235746414880794689084) (19306683238565753393548713) := rfl
  have hInt19 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19306683238565753393548713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101658550274813402117579232580761074436100228351737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9146159722724586217681 : Int) * (2148235746414880794689084 : Int) * (101658550274813402117579232580761074436100228351737 : Int) = (19648107258776970639998529924712898887938494204 : Int) * 5265459065063387289149649 * 19306683238565753393548713 := rfl
  have hBridge23 : ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH4) = N3.frac (19648107258776970639998529924712898887938494204) (101658550274813402117579232580761074436100228351737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101658550274813402117579232580761074436100228351737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (711609851923693814823054628065327521052701598462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101658550274813402117579232580761074436100228351737 + (19648107258776970639998529924712898887938494204 : Int) * 7) * (711609851923693814823054628065327521052701598462159 : Int) = (101796087025624840912059222290234064728315797811165 : Int) * 7 * 101658550274813402117579232580761074436100228351737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH4)) = N3.frac (101796087025624840912059222290234064728315797811165) (711609851923693814823054628065327521052701598462159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (711609851923693814823054628065327521052701598462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (711609851923693814823054628065327521052701598462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101796087025624840912059222290234064728315797811165 : Int) * 711609851923693814823054628065327521052701598462159 = (101796087025624840912059222290234064728315797811165 : Int) * 711609851923693814823054628065327521052701598462159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH4)) = q11EdgeS002G003082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 3 2 q11EdgeS002G003082F03LogH4 q11EdgeS002G003082F03LogH3 q11EdgeS002G003082F03LogH4_exact hBridge32
theorem q11EdgeS002G003082F03LogH2_exact : hsum (q11EdgeS002G003082F03LogY ^ 2) 2 4 = q11EdgeS002G003082F03LogH2 := by
  have hBridge1 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt2 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge6 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge8 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogH2 = N3.frac (3751607761955451988707636236973971159862299792505646774470300779535325674016) (18734762728000141524950552254275062555936728514272672723359167848026073160955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F03LogH3 = N3.frac (101796087025624840912059222290234064728315797811165) (711609851923693814823054628065327521052701598462159) := rfl
  have hInt19 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (711609851923693814823054628065327521052701598462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3746952545600028304990110450855012511187345702854534544671833569605214632191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9146159722724586217681 : Int) * (101796087025624840912059222290234064728315797811165 : Int) * (3746952545600028304990110450855012511187345702854534544671833569605214632191 : Int) = (931043271084736743505157223791729734990817930222445959693441986022208365 : Int) * 5265459065063387289149649 * 711609851923693814823054628065327521052701598462159 := rfl
  have hBridge23 : ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH3) = N3.frac (931043271084736743505157223791729734990817930222445959693441986022208365) (3746952545600028304990110450855012511187345702854534544671833569605214632191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3746952545600028304990110450855012511187345702854534544671833569605214632191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18734762728000141524950552254275062555936728514272672723359167848026073160955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3746952545600028304990110450855012511187345702854534544671833569605214632191 + (931043271084736743505157223791729734990817930222445959693441986022208365 : Int) * 5) * (18734762728000141524950552254275062555936728514272672723359167848026073160955 : Int) = (3751607761955451988707636236973971159862299792505646774470300779535325674016 : Int) * 5 * 3746952545600028304990110450855012511187345702854534544671833569605214632191 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH3)) = N3.frac (3751607761955451988707636236973971159862299792505646774470300779535325674016) (18734762728000141524950552254275062555936728514272672723359167848026073160955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18734762728000141524950552254275062555936728514272672723359167848026073160955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18734762728000141524950552254275062555936728514272672723359167848026073160955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3751607761955451988707636236973971159862299792505646774470300779535325674016 : Int) * 18734762728000141524950552254275062555936728514272672723359167848026073160955 = (3751607761955451988707636236973971159862299792505646774470300779535325674016 : Int) * 18734762728000141524950552254275062555936728514272672723359167848026073160955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH3)) = q11EdgeS002G003082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 2 3 q11EdgeS002G003082F03LogH3 q11EdgeS002G003082F03LogH2 q11EdgeS002G003082F03LogH3_exact hBridge32
theorem q11EdgeS002G003082F03LogH1_exact : hsum (q11EdgeS002G003082F03LogY ^ 2) 1 5 = q11EdgeS002G003082F03LogH1 := by
  have hBridge1 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt2 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge6 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge8 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogH1 = N3.frac (32916688216461197994223754201880769332554918772311833566217619131379760932184621467113364426574395161) (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F03LogH2 = N3.frac (3751607761955451988707636236973971159862299792505646774470300779535325674016) (18734762728000141524950552254275062555936728514272672723359167848026073160955) := rfl
  have hInt19 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18734762728000141524950552254275062555936728514272672723359167848026073160955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9146159722724586217681 : Int) * (3751607761955451988707636236973971159862299792505646774470300779535325674016 : Int) * (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 : Int) = (34312803807857882215880563749353437848993174996075104393657260581159230429947568662413785421476896 : Int) * 5265459065063387289149649 * 18734762728000141524950552254275062555936728514272672723359167848026073160955 := rfl
  have hBridge23 : ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH2) = N3.frac (34312803807857882215880563749353437848993174996075104393657260581159230429947568662413785421476896) (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 + (34312803807857882215880563749353437848993174996075104393657260581159230429947568662413785421476896 : Int) * 3) * (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 : Int) = (32916688216461197994223754201880769332554918772311833566217619131379760932184621467113364426574395161 : Int) * 3 * 98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH2)) = N3.frac (32916688216461197994223754201880769332554918772311833566217619131379760932184621467113364426574395161) (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32916688216461197994223754201880769332554918772311833566217619131379760932184621467113364426574395161 : Int) * 98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 = (32916688216461197994223754201880769332554918772311833566217619131379760932184621467113364426574395161 : Int) * 98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH2)) = q11EdgeS002G003082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 1 4 q11EdgeS002G003082F03LogH2 q11EdgeS002G003082F03LogH1 q11EdgeS002G003082F03LogH2_exact hBridge32
theorem q11EdgeS002G003082F03LogH0_exact : hsum (q11EdgeS002G003082F03LogY ^ 2) 0 6 = q11EdgeS002G003082F03LogH0 := by
  have hBridge1 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt2 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge6 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge8 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F03LogH0 = N3.frac (519723466380089790505611406022284868708044487259889845748154254220690364786361762988679822803617336102796459603939749210358596) (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F03LogH1 = N3.frac (32916688216461197994223754201880769332554918772311833566217619131379760932184621467113364426574395161) (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795) := rfl
  have hInt19 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9146159722724586217681 : Int) * (32916688216461197994223754201880769332554918772311833566217619131379760932184621467113364426574395161 : Int) * (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 : Int) = (301061287970880405083986850594202802858531638975506568440748823498185798027683643923014466935492749317148021675269259041641 : Int) * 5265459065063387289149649 * 98647126237960020336023620914394247684117776791947275385471885612395805105264021695352851923458754795 := rfl
  have hBridge23 : ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH1) = N3.frac (301061287970880405083986850594202802858531638975506568440748823498185798027683643923014466935492749317148021675269259041641) (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 + (301061287970880405083986850594202802858531638975506568440748823498185798027683643923014466935492749317148021675269259041641 : Int) * 1) * (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 : Int) = (519723466380089790505611406022284868708044487259889845748154254220690364786361762988679822803617336102796459603939749210358596 : Int) * 1 * 519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH1)) = N3.frac (519723466380089790505611406022284868708044487259889845748154254220690364786361762988679822803617336102796459603939749210358596) (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (519723466380089790505611406022284868708044487259889845748154254220690364786361762988679822803617336102796459603939749210358596 : Int) * 519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 = (519723466380089790505611406022284868708044487259889845748154254220690364786361762988679822803617336102796459603939749210358596 : Int) * 519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F03LogY ^ 2) * q11EdgeS002G003082F03LogH1)) = q11EdgeS002G003082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 0 5 q11EdgeS002G003082F03LogH1 q11EdgeS002G003082F03LogH0 q11EdgeS002G003082F03LogH1_exact hBridge32
theorem q11EdgeS002G003082F03LogP0_exact : (q11EdgeS002G003082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F03LogP0 := by
  have hBridge1 : q11EdgeS002G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082F03LogP1_exact : (q11EdgeS002G003082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F03LogP1 := by
  have hBridge1 : q11EdgeS002G003082F03LogP1 = N3.frac (9146159722724586217681) (5265459065063387289149649) := rfl
  have hBridge2 : q11EdgeS002G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt4 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge8 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge10 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9146159722724586217681 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 1 * 5265459065063387289149649 := rfl
  have hBridge15 : (q11EdgeS002G003082F03LogP0 * (q11EdgeS002G003082F03LogY ^ 2)) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9146159722724586217681 : Int) * 5265459065063387289149649 = (9146159722724586217681 : Int) * 5265459065063387289149649 := rfl
  have hBridge19 : (q11EdgeS002G003082F03LogP0 * (q11EdgeS002G003082F03LogY ^ 2)) = q11EdgeS002G003082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 0 q11EdgeS002G003082F03LogP0 q11EdgeS002G003082F03LogP1 q11EdgeS002G003082F03LogP0_exact hBridge19
theorem q11EdgeS002G003082F03LogP2_exact : (q11EdgeS002G003082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F03LogP2 := by
  have hBridge1 : q11EdgeS002G003082F03LogP2 = N3.frac (83652237673589479843065598076217257517017761) (27725059165858200577521608885662111209845516823201) := rfl
  have hBridge2 : q11EdgeS002G003082F03LogP1 = N3.frac (9146159722724586217681) (5265459065063387289149649) := rfl
  have hBridge3 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt4 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge8 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge10 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge9.trans hBridge8
  have hInt11 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27725059165858200577521608885662111209845516823201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9146159722724586217681 : Int) * (9146159722724586217681 : Int) * (27725059165858200577521608885662111209845516823201 : Int) = (83652237673589479843065598076217257517017761 : Int) * 5265459065063387289149649 * 5265459065063387289149649 := rfl
  have hBridge15 : (q11EdgeS002G003082F03LogP1 * (q11EdgeS002G003082F03LogY ^ 2)) = N3.frac (83652237673589479843065598076217257517017761) (27725059165858200577521608885662111209845516823201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27725059165858200577521608885662111209845516823201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27725059165858200577521608885662111209845516823201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83652237673589479843065598076217257517017761 : Int) * 27725059165858200577521608885662111209845516823201 = (83652237673589479843065598076217257517017761 : Int) * 27725059165858200577521608885662111209845516823201 := rfl
  have hBridge19 : (q11EdgeS002G003082F03LogP1 * (q11EdgeS002G003082F03LogY ^ 2)) = q11EdgeS002G003082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 1 q11EdgeS002G003082F03LogP1 q11EdgeS002G003082F03LogP2 q11EdgeS002G003082F03LogP1_exact hBridge19
theorem q11EdgeS002G003082F03LogP3_exact : (q11EdgeS002G003082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F03LogP3 := by
  have hBridge1 : q11EdgeS002G003082F03LogP3 = N3.frac (765096726925968342200035709994738057989465987801097106933889232241) (145985164114286817077536770812532954981325157254072774467733775439164206449) := rfl
  have hBridge2 : q11EdgeS002G003082F03LogP2 = N3.frac (83652237673589479843065598076217257517017761) (27725059165858200577521608885662111209845516823201) := rfl
  have hBridge3 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt4 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge8 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge10 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge9.trans hBridge8
  have hInt11 : (27725059165858200577521608885662111209845516823201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145985164114286817077536770812532954981325157254072774467733775439164206449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83652237673589479843065598076217257517017761 : Int) * (9146159722724586217681 : Int) * (145985164114286817077536770812532954981325157254072774467733775439164206449 : Int) = (765096726925968342200035709994738057989465987801097106933889232241 : Int) * 27725059165858200577521608885662111209845516823201 * 5265459065063387289149649 := rfl
  have hBridge15 : (q11EdgeS002G003082F03LogP2 * (q11EdgeS002G003082F03LogY ^ 2)) = N3.frac (765096726925968342200035709994738057989465987801097106933889232241) (145985164114286817077536770812532954981325157254072774467733775439164206449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145985164114286817077536770812532954981325157254072774467733775439164206449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145985164114286817077536770812532954981325157254072774467733775439164206449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (765096726925968342200035709994738057989465987801097106933889232241 : Int) * 145985164114286817077536770812532954981325157254072774467733775439164206449 = (765096726925968342200035709994738057989465987801097106933889232241 : Int) * 145985164114286817077536770812532954981325157254072774467733775439164206449 := rfl
  have hBridge19 : (q11EdgeS002G003082F03LogP2 * (q11EdgeS002G003082F03LogY ^ 2)) = q11EdgeS002G003082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 2 q11EdgeS002G003082F03LogP2 q11EdgeS002G003082F03LogP3 q11EdgeS002G003082F03LogP2_exact hBridge19
theorem q11EdgeS002G003082F03LogP4_exact : (q11EdgeS002G003082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F03LogP4 := by
  have hBridge1 : q11EdgeS002G003082F03LogP4 = N3.frac (6997696867798703070800479788888615831331974775766268110291256051587556394710519189453121) (768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401) := rfl
  have hBridge2 : q11EdgeS002G003082F03LogP3 = N3.frac (765096726925968342200035709994738057989465987801097106933889232241) (145985164114286817077536770812532954981325157254072774467733775439164206449) := rfl
  have hBridge3 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt4 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge8 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge10 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge9.trans hBridge8
  have hInt11 : (145985164114286817077536770812532954981325157254072774467733775439164206449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (765096726925968342200035709994738057989465987801097106933889232241 : Int) * (9146159722724586217681 : Int) * (768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401 : Int) = (6997696867798703070800479788888615831331974775766268110291256051587556394710519189453121 : Int) * 145985164114286817077536770812532954981325157254072774467733775439164206449 * 5265459065063387289149649 := rfl
  have hBridge15 : (q11EdgeS002G003082F03LogP3 * (q11EdgeS002G003082F03LogY ^ 2)) = N3.frac (6997696867798703070800479788888615831331974775766268110291256051587556394710519189453121) (768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6997696867798703070800479788888615831331974775766268110291256051587556394710519189453121 : Int) * 768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401 = (6997696867798703070800479788888615831331974775766268110291256051587556394710519189453121 : Int) * 768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401 := rfl
  have hBridge19 : (q11EdgeS002G003082F03LogP3 * (q11EdgeS002G003082F03LogY ^ 2)) = q11EdgeS002G003082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 3 q11EdgeS002G003082F03LogP3 q11EdgeS002G003082F03LogP4 q11EdgeS002G003082F03LogP3_exact hBridge19
theorem q11EdgeS002G003082F03LogP5_exact : (q11EdgeS002G003082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F03LogP5 := by
  have hBridge1 : q11EdgeS002G003082F03LogP5 = N3.frac (64002053244096491535909505485956640864090940820657716131647918096359371027411414163732802311781968812250832401) (4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249) := rfl
  have hBridge2 : q11EdgeS002G003082F03LogP4 = N3.frac (6997696867798703070800479788888615831331974775766268110291256051587556394710519189453121) (768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401) := rfl
  have hBridge3 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt4 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge8 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge10 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge9.trans hBridge8
  have hInt11 : (768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6997696867798703070800479788888615831331974775766268110291256051587556394710519189453121 : Int) * (9146159722724586217681 : Int) * (4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249 : Int) = (64002053244096491535909505485956640864090940820657716131647918096359371027411414163732802311781968812250832401 : Int) * 768678905750337820800184059073201930006112546430757990016664043732954325495563805418333911091886401 * 5265459065063387289149649 := rfl
  have hBridge15 : (q11EdgeS002G003082F03LogP4 * (q11EdgeS002G003082F03LogY ^ 2)) = N3.frac (64002053244096491535909505485956640864090940820657716131647918096359371027411414163732802311781968812250832401) (4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64002053244096491535909505485956640864090940820657716131647918096359371027411414163732802311781968812250832401 : Int) * 4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249 = (64002053244096491535909505485956640864090940820657716131647918096359371027411414163732802311781968812250832401 : Int) * 4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249 := rfl
  have hBridge19 : (q11EdgeS002G003082F03LogP4 * (q11EdgeS002G003082F03LogY ^ 2)) = q11EdgeS002G003082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 4 q11EdgeS002G003082F03LogP4 q11EdgeS002G003082F03LogP5 q11EdgeS002G003082F03LogP4_exact hBridge19
theorem q11EdgeS002G003082F03LogP6_exact : (q11EdgeS002G003082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F03LogP6 := by
  have hBridge1 : q11EdgeS002G003082F03LogP6 = N3.frac (585373001552829770851207288356801564279932281344660967213445018660635537763183144496265441235395272067873733151803087187684433882081) (21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601) := rfl
  have hBridge2 : q11EdgeS002G003082F03LogP5 = N3.frac (64002053244096491535909505485956640864090940820657716131647918096359371027411414163732802311781968812250832401) (4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249) := rfl
  have hBridge3 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hInt4 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge8 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge10 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge9.trans hBridge8
  have hInt11 : (4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64002053244096491535909505485956640864090940820657716131647918096359371027411414163732802311781968812250832401 : Int) * (9146159722724586217681 : Int) * (21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601 : Int) = (585373001552829770851207288356801564279932281344660967213445018660635537763183144496265441235395272067873733151803087187684433882081 : Int) * 4047447312406121377406707162376810383676773680162968876725040301796302693415590228660442662363754623533605025316346597023249 * 5265459065063387289149649 := rfl
  have hBridge15 : (q11EdgeS002G003082F03LogP5 * (q11EdgeS002G003082F03LogY ^ 2)) = N3.frac (585373001552829770851207288356801564279932281344660967213445018660635537763183144496265441235395272067873733151803087187684433882081) (21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (585373001552829770851207288356801564279932281344660967213445018660635537763183144496265441235395272067873733151803087187684433882081 : Int) * 21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601 = (585373001552829770851207288356801564279932281344660967213445018660635537763183144496265441235395272067873733151803087187684433882081 : Int) * 21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601 := rfl
  have hBridge19 : (q11EdgeS002G003082F03LogP5 * (q11EdgeS002G003082F03LogY ^ 2)) = q11EdgeS002G003082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03LogY ^ 2) 5 q11EdgeS002G003082F03LogP5 q11EdgeS002G003082F03LogP6 q11EdgeS002G003082F03LogP5_exact hBridge19
def q11EdgeS002G003082F03LogPositive : QI := ⟨((975579938567 : Rat) / 274877906944), ((1951159877135 : Rat) / 549755813888)⟩
theorem q11EdgeS002G003082F03LogPositive_exact : logPos q11EdgeS002G003082F03LogArgument q11EdgeS002G003082F03LogK = q11EdgeS002G003082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082F03LogArgument q11EdgeS002G003082F03LogK q11EdgeS002G003082F03LogDown q11EdgeS002G003082F03LogUp q11EdgeS002G003082F03LogY q11EdgeS002G003082F03LogH0 q11EdgeS002G003082F03LogP6 q11EdgeS002G003082F03LogPositive
    q11EdgeS002G003082F03LogDown_exact q11EdgeS002G003082F03LogUp_exact q11EdgeS002G003082F03LogY_exact q11EdgeS002G003082F03LogH0_exact q11EdgeS002G003082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F03LogDown = N3.frac (1195147184567) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082F03LogUp = N3.frac (149393398071) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G003082F03LogY = N3.frac (95635556791) (2294658812343) := rfl
  have hBridge7 : q11EdgeS002G003082F03LogH0 = N3.frac (519723466380089790505611406022284868708044487259889845748154254220690364786361762988679822803617336102796459603939749210358596) (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955) := rfl
  have hBridge8 : q11EdgeS002G003082F03LogP6 = N3.frac (585373001552829770851207288356801564279932281344660967213445018660635537763183144496265441235395272067873733151803087187684433882081) (21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1195147184567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195147184566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2294658812343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294658812342 rfl
  have hInt15 : (0 : Int) * 2294658812343 ≤ (95635556791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95635556791 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G003082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95635556791 : Int) * (519723466380089790505611406022284868708044487259889845748154254220690364786361762988679822803617336102796459603939749210358596 : Int) * (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 : Int) = (49704043084608456351578692224821583972908167359897671319451836062951084828752606966574771083851162587091125426366317252949546913233025436 : Int) * 2294658812343 * 519422405092118910100527419171690665905185955620914339179713505397192178988334079344756808336681843353479311582264479951316955 := rfl
  have hBridge21 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0) = N3.frac (49704043084608456351578692224821583972908167359897671319451836062951084828752606966574771083851162587091125426366317252949546913233025436) (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (49704043084608456351578692224821583972908167359897671319451836062951084828752606966574771083851162587091125426366317252949546913233025436 : Int) * (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 : Int) = (99408086169216912703157384449643167945816334719795342638903672125902169657505213933149542167702325174182250852732634505899093826466050872 : Int) * 1 * 1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) = N3.frac (99408086169216912703157384449643167945816334719795342638903672125902169657505213933149542167702325174182250852732634505899093826466050872) (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48903007106565759842564085656124803994365190768848937002666559619463749169285102049130273733150423062570847006422530713886718396473454989259035192697824778045143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95635556791 : Int) * (585373001552829770851207288356801564279932281344660967213445018660635537763183144496265441235395272067873733151803087187684433882081 : Int) * (48903007106565759842564085656124803994365190768848937002666559619463749169285102049130273733150423062570847006422530713886718396473454989259035192697824778045143 : Int) = (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071 : Int) * 2294658812343 * 21311668141475255481265888963910423855964481130998362982223660149333361433108670395908077940152591333956670234108596020586728499405430175979893189601 := rfl
  have hBridge31 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) = N3.frac (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071) (48903007106565759842564085656124803994365190768848937002666559619463749169285102049130273733150423062570847006422530713886718396473454989259035192697824778045143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2294658812343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (95635556791 : Int) * (95635556791 : Int) * (5265459065063387289149649 : Int) = (9146159722724586217681 : Int) * 2294658812343 * 2294658812343 := rfl
  have hBridge36 : (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) = N3.frac (9146159722724586217681) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G003082F03LogY ^ 2) = (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogY) := pow_two q11EdgeS002G003082F03LogY
  have hBridge38 : (q11EdgeS002G003082F03LogY ^ 2) = N3.frac (9146159722724586217681) (5265459065063387289149649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5265459065063387289149649 - (9146159722724586217681 : Int) * 1) * (5265459065063387289149649 : Int) = (5256312905340662702931968 : Int) * 1 * 5265459065063387289149649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2)) = N3.frac (5256312905340662702931968) (5265459065063387289149649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48903007106565759842564085656124803994365190768848937002666559619463749169285102049130273733150423062570847006422530713886718396473454989259035192697824778045143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5265459065063387289149649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48818062050799230676211663883833898039746158935944916947686437912153582085835759673957458825556917708319516098185138072702505652836170135701533069497239104126976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5256312905340662702931968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071 : Int) * 5265459065063387289149649 * (48818062050799230676211663883833898039746158935944916947686437912153582085835759673957458825556917708319516098185138072702505652836170135701533069497239104126976 : Int) = (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071 : Int) * 48903007106565759842564085656124803994365190768848937002666559619463749169285102049130273733150423062570847006422530713886718396473454989259035192697824778045143 * (5256312905340662702931968 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))) = N3.frac (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071) (48818062050799230676211663883833898039746158935944916947686437912153582085835759673957458825556917708319516098185138072702505652836170135701533069497239104126976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48818062050799230676211663883833898039746158935944916947686437912153582085835759673957458825556917708319516098185138072702505652836170135701533069497239104126976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071 : Int) * (24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488 : Int) = (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071 : Int) * 1 * 48818062050799230676211663883833898039746158935944916947686437912153582085835759673957458825556917708319516098185138072702505652836170135701533069497239104126976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2)))) = N3.frac (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071) (24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G003082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G003082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G003082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G003082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149393398071 : Int) * 1099511627776 - (1195147184567 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G003082F03LogUp - q11EdgeS002G003082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195147184567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1195147184567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1195147184567 : Int) = (1 : Int) * 1099511627776 * (1195147184567 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G003082F03LogUp - q11EdgeS002G003082F03LogDown) / q11EdgeS002G003082F03LogDown) = N3.frac (1) (1195147184567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((99408086169216912703157384449643167945816334719795342638903672125902169657505213933149542167702325174182250852732634505899093826466050872 : Int) * 24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488 - (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071 : Int) * 1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565) * (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) = (111968572762815318202441991223880700722643367292018024892662584790664882460296683217993442779549886365208700842614213107642041436667792695365728159007590707316687 : Int) * 1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 * 24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) = N3.frac (111968572762815318202441991223880700722643367292018024892662584790664882460296683217993442779549886365208700842614213107642041436667792695365728159007590707316687) (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G003082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((111968572762815318202441991223880700722643367292018024892662584790664882460296683217993442779549886365208700842614213107642041436667792695365728159007590707316687 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840) * (25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 : Int) = (90879585409416355443320497266883085070142832515609617235670324424695518425141435593336693629437622606052004161566410616716717339057532387652943726109996683616603603903819570003 : Int) * 1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) + ((q11EdgeS002G003082F03LogK : Rat) * L2.lo)) = N3.frac (90879585409416355443320497266883085070142832515609617235670324424695518425141435593336693629437622606052004161566410616716717339057532387652943726109996683616603603903819570003) (25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((99408086169216912703157384449643167945816334719795342638903672125902169657505213933149542167702325174182250852732634505899093826466050872 : Int) * 24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488 + (55982472933923782736996151036560009071811100714171513774582410100875264727903726724406552692678317741180034413456443568786919152316442072762071 : Int) * 1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565) * (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) = (111968572762815324360514013955496801792219981313619022791883663349531397664361794314272562848959826049929497037229164637445826916876585261926834913816218711144497 : Int) * 1191897199173026213760607834414418632233372807969650802673860065133718325924298957761351985462013639950946805452180255707603498419059175565 * 24409031025399615338105831941916949019873079467972458473843218956076791042917879836978729412778458854159758049092569036351252826418085067850766534748619552063488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) = N3.frac (111968572762815324360514013955496801792219981313619022791883663349531397664361794314272562848959826049929497037229164637445826916876585261926834913816218711144497) (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195147184567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((111968572762815324360514013955496801792219981313619022791883663349531397664361794314272562848959826049929497037229164637445826916876585261926834913816218711144497 : Int) * 1195147184567 + (1 : Int) * 1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840) * (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) = (111968572763938614214460633384094382406852131915411839281941977594949318395899293759678712260502549813196206841238176329035924549460501008138319482423025894996017 : Int) * 1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 * 1195147184567 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) + ((q11EdgeS002G003082F03LogUp - q11EdgeS002G003082F03LogDown) / q11EdgeS002G003082F03LogDown)) = N3.frac (111968572763938614214460633384094382406852131915411839281941977594949318395899293759678712260502549813196206841238176329035924549460501008138319482423025894996017) (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G003082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((111968572763938614214460633384094382406852131915411839281941977594949318395899293759678712260502549813196206841238176329035924549460501008138319482423025894996017 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840) * (25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 : Int) = (90879585409437780614576202636683625534585807910953797826676498314961495560149474986849541282211576623751372764073773734054665500684217812415081822932361654421548420437020222637 : Int) * 1342496706396978843595820756805432196093019370738485216061377042584223507360483391033830117702815236978786692700091296999318905452994678731792159411174075363491840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) + ((q11EdgeS002G003082F03LogUp - q11EdgeS002G003082F03LogDown) / q11EdgeS002G003082F03LogDown)) + ((q11EdgeS002G003082F03LogK : Rat) * L2.hi)) = N3.frac (90879585409437780614576202636683625534585807910953797826676498314961495560149474986849541282211576623751372764073773734054665500684217812415081822932361654421548420437020222637) (25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902319754268 : Int) * 25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 ≤ (90879585409416355443320497266883085070142832515609617235670324424695518425141435593336693629437622606052004161566410616716717339057532387652943726109996683616603603903819570003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16789792805605377681693910168024319912220783006522128498682571514299104863748332953864444388638049655083806745191444972977399910161421156036431008928985846436603557802911203328 rfl
  have hInt114 : (90879585409416355443320497266883085070142832515609617235670324424695518425141435593336693629437622606052004161566410616716717339057532387652943726109996683616603603903819570003 : Int) * 1099511627776 < ((3902319754268 : Int)+1) * 25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8816299769410240520435849750292181630691116002009159954636540168291828122711082310910452570720456299254013168674432121278408070433112358592783457379113430363396442197088796671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) + ((q11EdgeS002G003082F03LogK : Rat) * L2.lo))) = N3.frac (3902319754268) 1099511627776 := root129_rdn_cert (3902319754268 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902319754270 : Int)-1) * 25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 < (90879585409437780614576202636683625534585807910953797826676498314961495560149474986849541282211576623751372764073773734054665500684217812415081822932361654421548420437020222637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14740925153329936556020428753958744432906017384094799797418381135594480284931855159680571205687430451043123001078638964785223349279324092668418714328478785909730282637793165311 rfl
  have hInt118 : (90879585409437780614576202636683625534585807910953797826676498314961495560149474986849541282211576623751372764073773734054665500684217812415081822932361654421548420437020222637 : Int) * 1099511627776 ≤ (3902319754270 : Int) * 25606092575015618202129759918316501542911899008531288453319111682590932986459415264774896959358505954337819913865877094255807980594533514629214466308099276800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10865167421685681646109331164357757110005881624436488655900730546996452701527560105094325753671075503294696912787238129470584631315209421960795751979620490890269717362206834688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) + ((q11EdgeS002G003082F03LogUp - q11EdgeS002G003082F03LogDown) / q11EdgeS002G003082F03LogDown)) + ((q11EdgeS002G003082F03LogK : Rat) * L2.hi))) = N3.frac (3902319754270) 1099511627776 := root129_rup_cert (3902319754270 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G003082F03LogPositive.lo = N3.frac (975579938567) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G003082F03LogPositive.hi = N3.frac (1951159877135) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902319754268 : Int) * 274877906944 = (975579938567 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) + ((q11EdgeS002G003082F03LogK : Rat) * L2.lo))) = q11EdgeS002G003082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902319754270 : Int) * 549755813888 = (1951159877135 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F03LogY * q11EdgeS002G003082F03LogP6) / ((1 : Rat) - (q11EdgeS002G003082F03LogY ^ 2))))) + ((q11EdgeS002G003082F03LogUp - q11EdgeS002G003082F03LogDown) / q11EdgeS002G003082F03LogDown)) + ((q11EdgeS002G003082F03LogK : Rat) * L2.hi))) = q11EdgeS002G003082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G003082F03LogValue : QI := ⟨((975579938567 : Rat) / 274877906944), ((1951159877135 : Rat) / 549755813888)⟩
theorem q11EdgeS002G003082F03LogValue_exact : logI q11EdgeS002G003082F03LogArgument = q11EdgeS002G003082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082F03LogArgument q11EdgeS002G003082F03LogK q11EdgeS002G003082F03LogPositive q11EdgeS002G003082F03LogValue q11EdgeS002G003082F03LogK_exact q11EdgeS002G003082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F03LogArgument = N3.frac (54796978085957202853260536312398571060931801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (54796978085957202853260536312398571060931801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54796978085957202853260536312398571060931800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F03LogPositive.lo = N3.frac (975579938567) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G003082F03LogPositive.hi = N3.frac (1951159877135) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G003082F03LogValue.lo = N3.frac (975579938567) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G003082F03LogValue.hi = N3.frac (1951159877135) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975579938567 : Int) * 274877906944 = (975579938567 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G003082F03LogPositive.lo = q11EdgeS002G003082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1951159877135 : Int) * 549755813888 = (1951159877135 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G003082F03LogPositive.hi = q11EdgeS002G003082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082F03AtanMagnitude : Rat := ((2466740491855409281783 : Rat) / 61192046075000000000)
def q11EdgeS002G003082F03AtanReduced : Rat := ((61192046075000000000 : Rat) / 2466740491855409281783)
def q11EdgeS002G003082F03AtanRatio : Rat := ((61192046075000000000 : Rat) / 2466740491855409281783)
def q11EdgeS002G003082F03AtanDown : Rat := ((27275413205 : Rat) / 1099511627776)
def q11EdgeS002G003082F03AtanUp : Rat := ((13637706603 : Rat) / 549755813888)
def q11EdgeS002G003082F03AtanIndex : Nat := 0
theorem q11EdgeS002G003082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082F03AtanArgument = q11EdgeS002G003082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082F03AtanArgument = N3.frac (2466740491855409281783) (61192046075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt5 : (0 : Int) * 61192046075000000000 ≤ (2466740491855409281783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2466740491855409281783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082F03AtanMagnitude = N3.frac (2466740491855409281783) (61192046075000000000) := rfl
  have hInt8 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2466740491855409281783 : Int) * 61192046075000000000 = (2466740491855409281783 : Int) * 61192046075000000000 := rfl
  have hBridge11 : q11EdgeS002G003082F03AtanArgument = q11EdgeS002G003082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082F03AtanMagnitude = q11EdgeS002G003082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G003082F03AtanMagnitude = N3.frac (2466740491855409281783) (61192046075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt5 : (1 : Int) * 61192046075000000000 < (2466740491855409281783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2405548445780409281782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 61192046075000000000 * (2466740491855409281783 : Int) = (61192046075000000000 : Int) * 1 * (2466740491855409281783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082F03AtanMagnitude) = N3.frac (61192046075000000000) (2466740491855409281783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082F03AtanReduced = N3.frac (61192046075000000000) (2466740491855409281783) := rfl
  have hInt14 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61192046075000000000 : Int) * 2466740491855409281783 = (61192046075000000000 : Int) * 2466740491855409281783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082F03AtanMagnitude) = q11EdgeS002G003082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082F03AtanIndex_exact : atIdx q11EdgeS002G003082F03AtanReduced = q11EdgeS002G003082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G003082F03AtanReduced = N3.frac (61192046075000000000) (2466740491855409281783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2466740491855409281783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2466740491855409281782 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (61192046075000000000 : Int) * 8 < (1 : Int) * 2466740491855409281783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1977204123255409281782 rfl
  have hBridge13 : q11EdgeS002G003082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082F03AtanIndex]
theorem q11EdgeS002G003082F03AtanRatio_exact : (q11EdgeS002G003082F03AtanReduced - (q11EdgeS002G003082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082F03AtanReduced * ((q11EdgeS002G003082F03AtanIndex : Rat) / 4)) = q11EdgeS002G003082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G003082F03AtanReduced = N3.frac (61192046075000000000) (2466740491855409281783) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((61192046075000000000 : Int) * 1 - (0 : Int) * 2466740491855409281783) * (2466740491855409281783 : Int) = (61192046075000000000 : Int) * 2466740491855409281783 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082F03AtanReduced - ((q11EdgeS002G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (61192046075000000000) (2466740491855409281783) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61192046075000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2466740491855409281783 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082F03AtanReduced * ((q11EdgeS002G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082F03AtanReduced * ((q11EdgeS002G003082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (61192046075000000000 : Int) * 1 * (2466740491855409281783 : Int) = (61192046075000000000 : Int) * 2466740491855409281783 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F03AtanReduced - ((q11EdgeS002G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F03AtanReduced * ((q11EdgeS002G003082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (61192046075000000000) (2466740491855409281783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082F03AtanRatio = N3.frac (61192046075000000000) (2466740491855409281783) := rfl
  have hInt35 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2466740491855409281783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (61192046075000000000 : Int) * 2466740491855409281783 = (61192046075000000000 : Int) * 2466740491855409281783 := rfl
  have hBridge38 : ((q11EdgeS002G003082F03AtanReduced - ((q11EdgeS002G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F03AtanReduced * ((q11EdgeS002G003082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082F03AtanDown_exact : rdn q11EdgeS002G003082F03AtanRatio = q11EdgeS002G003082F03AtanDown := by
  have hBridge1 : q11EdgeS002G003082F03AtanRatio = N3.frac (61192046075000000000) (2466740491855409281783) := rfl
  have hInt2 : 0 < (2466740491855409281783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27275413205 : Int) * 2466740491855409281783 ≤ (61192046075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2006016504176395855485 rfl
  have hInt4 : (61192046075000000000 : Int) * 1099511627776 < ((27275413205 : Int)+1) * 2466740491855409281783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460723987679013426297 rfl
  have hBridge5 : (rdn q11EdgeS002G003082F03AtanRatio) = N3.frac (27275413205) 1099511627776 := root129_rdn_cert (27275413205 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27275413205 : Int) * 1099511627776 = (27275413205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082F03AtanRatio) = q11EdgeS002G003082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082F03AtanUp_exact : rup q11EdgeS002G003082F03AtanRatio = q11EdgeS002G003082F03AtanUp := by
  have hBridge1 : q11EdgeS002G003082F03AtanRatio = N3.frac (61192046075000000000) (2466740491855409281783) := rfl
  have hInt2 : 0 < (2466740491855409281783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27275413206 : Int)-1) * 2466740491855409281783 < (61192046075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2006016504176395855484 rfl
  have hInt4 : (61192046075000000000 : Int) * 1099511627776 ≤ (27275413206 : Int) * 2466740491855409281783 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 460723987679013426298 rfl
  have hBridge5 : (rup q11EdgeS002G003082F03AtanRatio) = N3.frac (27275413206) 1099511627776 := root129_rup_cert (27275413206 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F03AtanUp = N3.frac (13637706603) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27275413206 : Int) * 549755813888 = (13637706603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082F03AtanRatio) = q11EdgeS002G003082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082F03AtanH0 : Rat := ((1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G003082F03AtanH1 : Rat := ((493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G003082F03AtanH2 : Rat := ((1223887069037972104546205419437262092327454560829104022441936284056537714893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G003082F03AtanH3 : Rat := ((144619444846447013085989442277875814868809494861199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G003082F03AtanH4 : Rat := ((13291488482271389526419711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G003082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F03AtanP1 : Rat := ((743948165503488372025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G003082F03AtanP2 : Rat := ((553458872956005726187172709014384802600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G003082F03AtanP3 : Rat := ((411744713217248692653850205933888030197783843171414667497515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G003082F03AtanP4 : Rat := ((306316724053732086596133885303234728414970156296937948300085375232108947763250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G003082F03AtanP5 : Rat := ((227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G003082F03AtanP6 : Rat := ((169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G003082F03AtanH6_exact : hsum (-q11EdgeS002G003082F03AtanDown ^ 2) 6 0 = q11EdgeS002G003082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge8 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (-743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082F03AtanH5_exact : hsum (-q11EdgeS002G003082F03AtanDown ^ 2) 5 1 = q11EdgeS002G003082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge8 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (-743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-743948165503488372025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH6)) = q11EdgeS002G003082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F03AtanDown ^ 2) 5 0 q11EdgeS002G003082F03AtanH6 q11EdgeS002G003082F03AtanH5 q11EdgeS002G003082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_69ef7b59bfc62806 : q11EdgeS002G003082F03AtanH4 = N3.frac (13291488482271389526419711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanH4_exact : hsum (-q11EdgeS002G003082F03AtanDown ^ 2) 4 2 = q11EdgeS002G003082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge8 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (-743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F03AtanH4 = N3.frac (13291488482271389526419711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69ef7b59bfc62806
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-743948165503488372025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-743948165503488372025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH5) = N3.frac (-743948165503488372025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-743948165503488372025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291488482271389526419711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH5)) = N3.frac (13291488482271389526419711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291488482271389526419711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291488482271389526419711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH5)) = q11EdgeS002G003082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F03AtanDown ^ 2) 4 1 q11EdgeS002G003082F03AtanH5 q11EdgeS002G003082F03AtanH4 q11EdgeS002G003082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04f984ad26e40121 : q11EdgeS002G003082F03AtanH3 = N3.frac (144619444846447013085989442277875814868809494861199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanH3_exact : hsum (-q11EdgeS002G003082F03AtanDown ^ 2) 3 3 = q11EdgeS002G003082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge8 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (-743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F03AtanH3 = N3.frac (144619444846447013085989442277875814868809494861199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04f984ad26e40121
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F03AtanH4 = N3.frac (13291488482271389526419711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69ef7b59bfc62806
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-743948165503488372025 : Int) * (13291488482271389526419711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9888178473196545167908023005172011018260984775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH4) = N3.frac (-9888178473196545167908023005172011018260984775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9888178473196545167908023005172011018260984775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144619444846447013085989442277875814868809494861199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH4)) = N3.frac (144619444846447013085989442277875814868809494861199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144619444846447013085989442277875814868809494861199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144619444846447013085989442277875814868809494861199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH4)) = q11EdgeS002G003082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F03AtanDown ^ 2) 3 2 q11EdgeS002G003082F03AtanH4 q11EdgeS002G003082F03AtanH3 q11EdgeS002G003082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_caf58ff4927c715a : q11EdgeS002G003082F03AtanH2 = N3.frac (1223887069037972104546205419437262092327454560829104022441936284056537714893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanH2_exact : hsum (-q11EdgeS002G003082F03AtanDown ^ 2) 2 4 = q11EdgeS002G003082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge8 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (-743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F03AtanH2 = N3.frac (1223887069037972104546205419437262092327454560829104022441936284056537714893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_caf58ff4927c715a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F03AtanH3 = N3.frac (144619444846447013085989442277875814868809494861199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04f984ad26e40121
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-743948165503488372025 : Int) * (144619444846447013085989442277875814868809494861199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-107589370689647171003949715516087828198355941139983107267362687849557975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH3) = N3.frac (-107589370689647171003949715516087828198355941139983107267362687849557975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-107589370689647171003949715516087828198355941139983107267362687849557975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223887069037972104546205419437262092327454560829104022441936284056537714893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH3)) = N3.frac (1223887069037972104546205419437262092327454560829104022441936284056537714893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223887069037972104546205419437262092327454560829104022441936284056537714893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223887069037972104546205419437262092327454560829104022441936284056537714893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH3)) = q11EdgeS002G003082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F03AtanDown ^ 2) 2 3 q11EdgeS002G003082F03AtanH3 q11EdgeS002G003082F03AtanH2 q11EdgeS002G003082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9fd2458285701f36 : q11EdgeS002G003082F03AtanH1 = N3.frac (493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanH1_exact : hsum (-q11EdgeS002G003082F03AtanDown ^ 2) 1 5 = q11EdgeS002G003082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge8 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (-743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F03AtanH1 = N3.frac (493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9fd2458285701f36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F03AtanH2 = N3.frac (1223887069037972104546205419437262092327454560829104022441936284056537714893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_caf58ff4927c715a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-743948165503488372025 : Int) * (1223887069037972104546205419437262092327454560829104022441936284056537714893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-182101707958848114086143007465747706846953956427777631226760847213889910799268931694898033413665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH2) = N3.frac (-182101707958848114086143007465747706846953956427777631226760847213889910799268931694898033413665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-182101707958848114086143007465747706846953956427777631226760847213889910799268931694898033413665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH2)) = N3.frac (493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH2)) = q11EdgeS002G003082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F03AtanDown ^ 2) 1 4 q11EdgeS002G003082F03AtanH2 q11EdgeS002G003082F03AtanH1 q11EdgeS002G003082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea5e8840e209e6e7 : q11EdgeS002G003082F03AtanH0 = N3.frac (1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanH0_exact : hsum (-q11EdgeS002G003082F03AtanDown ^ 2) 0 6 = q11EdgeS002G003082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge8 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (-743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F03AtanH0 = N3.frac (1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea5e8840e209e6e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F03AtanH1 = N3.frac (493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9fd2458285701f36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-743948165503488372025 : Int) * (493230903589771380919163871117700790766377790707959012226539850559718866744528698123609344048935391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-366938225895238356285161696273235967902943789397958863990813341399644693687571286017778780476207895190284116948996836775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH1) = N3.frac (-366938225895238356285161696273235967902943789397958863990813341399644693687571286017778780476207895190284116948996836775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-366938225895238356285161696273235967902943789397958863990813341399644693687571286017778780476207895190284116948996836775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH1)) = N3.frac (1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F03AtanDown ^ 2)) * q11EdgeS002G003082F03AtanH1)) = q11EdgeS002G003082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F03AtanDown ^ 2) 0 5 q11EdgeS002G003082F03AtanH1 q11EdgeS002G003082F03AtanH0 q11EdgeS002G003082F03AtanH1_exact hBridge33
theorem q11EdgeS002G003082F03AtanP0_exact : (q11EdgeS002G003082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6511967e9bd3b02b : q11EdgeS002G003082F03AtanP1 = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanP1_exact : (q11EdgeS002G003082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G003082F03AtanP1 = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6511967e9bd3b02b
  have hBridge2 : q11EdgeS002G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge10 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (743948165503488372025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F03AtanP0 * (q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (743948165503488372025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (743948165503488372025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F03AtanP0 * (q11EdgeS002G003082F03AtanDown ^ 2)) = q11EdgeS002G003082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03AtanDown ^ 2) 0 q11EdgeS002G003082F03AtanP0 q11EdgeS002G003082F03AtanP1 q11EdgeS002G003082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fae8e64227657ef2 : q11EdgeS002G003082F03AtanP2 = N3.frac (553458872956005726187172709014384802600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanP2_exact : (q11EdgeS002G003082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G003082F03AtanP2 = N3.frac (553458872956005726187172709014384802600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fae8e64227657ef2
  have hBridge2 : q11EdgeS002G003082F03AtanP1 = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6511967e9bd3b02b
  have hBridge3 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge10 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (743948165503488372025 : Int) * (743948165503488372025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (553458872956005726187172709014384802600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F03AtanP1 * (q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (553458872956005726187172709014384802600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (553458872956005726187172709014384802600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (553458872956005726187172709014384802600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F03AtanP1 * (q11EdgeS002G003082F03AtanDown ^ 2)) = q11EdgeS002G003082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03AtanDown ^ 2) 1 q11EdgeS002G003082F03AtanP1 q11EdgeS002G003082F03AtanP2 q11EdgeS002G003082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72babc28b5ccf172 : q11EdgeS002G003082F03AtanP3 = N3.frac (411744713217248692653850205933888030197783843171414667497515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanP3_exact : (q11EdgeS002G003082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G003082F03AtanP3 = N3.frac (411744713217248692653850205933888030197783843171414667497515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72babc28b5ccf172
  have hBridge2 : q11EdgeS002G003082F03AtanP2 = N3.frac (553458872956005726187172709014384802600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fae8e64227657ef2
  have hBridge3 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge10 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (553458872956005726187172709014384802600625 : Int) * (743948165503488372025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (411744713217248692653850205933888030197783843171414667497515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F03AtanP2 * (q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (411744713217248692653850205933888030197783843171414667497515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (411744713217248692653850205933888030197783843171414667497515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (411744713217248692653850205933888030197783843171414667497515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F03AtanP2 * (q11EdgeS002G003082F03AtanDown ^ 2)) = q11EdgeS002G003082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03AtanDown ^ 2) 2 q11EdgeS002G003082F03AtanP2 q11EdgeS002G003082F03AtanP3 q11EdgeS002G003082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01b144ba8d28d6bf : q11EdgeS002G003082F03AtanP4 = N3.frac (306316724053732086596133885303234728414970156296937948300085375232108947763250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanP4_exact : (q11EdgeS002G003082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G003082F03AtanP4 = N3.frac (306316724053732086596133885303234728414970156296937948300085375232108947763250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01b144ba8d28d6bf
  have hBridge2 : q11EdgeS002G003082F03AtanP3 = N3.frac (411744713217248692653850205933888030197783843171414667497515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72babc28b5ccf172
  have hBridge3 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge10 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (411744713217248692653850205933888030197783843171414667497515625 : Int) * (743948165503488372025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (306316724053732086596133885303234728414970156296937948300085375232108947763250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F03AtanP3 * (q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (306316724053732086596133885303234728414970156296937948300085375232108947763250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306316724053732086596133885303234728414970156296937948300085375232108947763250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (306316724053732086596133885303234728414970156296937948300085375232108947763250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F03AtanP3 * (q11EdgeS002G003082F03AtanDown ^ 2)) = q11EdgeS002G003082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03AtanDown ^ 2) 3 q11EdgeS002G003082F03AtanP3 q11EdgeS002G003082F03AtanP4 q11EdgeS002G003082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a92d9d992f553a7e : q11EdgeS002G003082F03AtanP5 = N3.frac (227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanP5_exact : (q11EdgeS002G003082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G003082F03AtanP5 = N3.frac (227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a92d9d992f553a7e
  have hBridge2 : q11EdgeS002G003082F03AtanP4 = N3.frac (306316724053732086596133885303234728414970156296937948300085375232108947763250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01b144ba8d28d6bf
  have hBridge3 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge10 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306316724053732086596133885303234728414970156296937948300085375232108947763250390625 : Int) * (743948165503488372025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F03AtanP4 * (q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F03AtanP4 * (q11EdgeS002G003082F03AtanDown ^ 2)) = q11EdgeS002G003082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03AtanDown ^ 2) 4 q11EdgeS002G003082F03AtanP4 q11EdgeS002G003082F03AtanP5 q11EdgeS002G003082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9f171faba72d68f2 : q11EdgeS002G003082F03AtanP6 = N3.frac (169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanP6_exact : (q11EdgeS002G003082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G003082F03AtanP6 = N3.frac (169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9f171faba72d68f2
  have hBridge2 : q11EdgeS002G003082F03AtanP5 = N3.frac (227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a92d9d992f553a7e
  have hBridge3 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27275413205 : Int) * (27275413205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (743948165503488372025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F03AtanDown ^ 2) = (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanDown) := pow_two q11EdgeS002G003082F03AtanDown
  have hBridge10 : (q11EdgeS002G003082F03AtanDown ^ 2) = N3.frac (743948165503488372025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227883764922812255942659626971455718338854133182966514389618474329317502512676773157756657423226572265625 : Int) * (743948165503488372025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F03AtanP5 * (q11EdgeS002G003082F03AtanDown ^ 2)) = N3.frac (169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F03AtanP5 * (q11EdgeS002G003082F03AtanDown ^ 2)) = q11EdgeS002G003082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F03AtanDown ^ 2) 5 q11EdgeS002G003082F03AtanP5 q11EdgeS002G003082F03AtanP6 q11EdgeS002G003082F03AtanP5_exact hBridge19
def q11EdgeS002G003082F03AtanSeries : QI := ⟨((766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Rat) / (9009 * 2 ^ 520)), ((766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G003082F03AtanShifted : QI := ⟨((766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Rat) / (9009 * 2 ^ 520)), ((766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G003082F03AtanPositive : QI := ⟨((4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G003082F03AtanValue : QI := ⟨((1699839005817 : Rat) / 1099511627776), ((1699839005819 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33f028357b0052d8 : q11EdgeS002G003082F03AtanSeries.lo = N3.frac (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b80d10f03a8bea6f : q11EdgeS002G003082F03AtanSeries.hi = N3.frac (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanSeries_exact : atser q11EdgeS002G003082F03AtanRatio = q11EdgeS002G003082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082F03AtanRatio q11EdgeS002G003082F03AtanDown q11EdgeS002G003082F03AtanUp q11EdgeS002G003082F03AtanH0 q11EdgeS002G003082F03AtanP6 q11EdgeS002G003082F03AtanSeries
    q11EdgeS002G003082F03AtanDown_exact q11EdgeS002G003082F03AtanUp_exact q11EdgeS002G003082F03AtanH0_exact q11EdgeS002G003082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F03AtanDown = N3.frac (27275413205) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082F03AtanUp = N3.frac (13637706603) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082F03AtanH0 = N3.frac (1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea5e8840e209e6e7
  have hBridge7 : q11EdgeS002G003082F03AtanP6 = N3.frac (169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9f171faba72d68f2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27275413205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27275413205 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (27275413205 : Int) * (1789132227288332414275266824501813992942583170641253935527656120741269157363983376592326451042659309289890614060165016072793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (48799320777671243274753143249915194929559909819319225910849250398365487163224815181306828784439735742921661627742183543870895433431565 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanH0) = N3.frac (48799320777671243274753143249915194929559909819319225910849250398365487163224815181306828784439735742921661627742183543870895433431565) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27275413205 : Int) * (169533708862354370259966517234286316369499401354940152456837100817513103897621097698280796248772154763377589620865547119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4624101961396885917978150027029913072255451630956129526305927852171913209309711456246283135801674495069332758346027087422957911376953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanP6) = N3.frac (4624101961396885917978150027029913072255451630956129526305927852171913209309711456246283135801674495069332758346027087422957911376953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4624101961396885917978150027029913072255451630956129526305927852171913209309711456246283135801674495069332758346027087422957911376953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4624101961396885917978150027029913072255451630956129526305927852171913209309711456246283135801674495069332758346027087422957911376953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanP6) / (13 : Rat)) = N3.frac (4624101961396885917978150027029913072255451630956129526305927852171913209309711456246283135801674495069332758346027087422957911376953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((48799320777671243274753143249915194929559909819319225910849250398365487163224815181306828784439735742921661627742183543870895433431565 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4624101961396885917978150027029913072255451630956129526305927852171913209309711456246283135801674495069332758346027087422957911376953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanH0) - ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanP6) / (13 : Rat))) = N3.frac (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((48799320777671243274753143249915194929559909819319225910849250398365487163224815181306828784439735742921661627742183543870895433431565 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4624101961396885917978150027029913072255451630956129526305927852171913209309711456246283135801674495069332758346027087422957911376953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (766931865281184342281460216711308191126160712435592620700840222510332743693415708335196053798999601421779485712878277918656402615210718425752511888575853506345 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanH0) + ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanP6) / (13 : Rat))) = N3.frac (766931865281184342281460216711308191126160712435592620700840222510332743693415708335196053798999601421779485712878277918656402615210718425752511888575853506345) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13637706603 : Int) * 1099511627776 - (27275413205 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G003082F03AtanUp - q11EdgeS002G003082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((766931865281184342281460216711308191126160712435592620700840222510332743693415708335196053798999601421779485712878277918656402615210718425752511888575853506345 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanH0) + ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F03AtanUp - q11EdgeS002G003082F03AtanDown)) = N3.frac (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082F03AtanSeries.lo = N3.frac (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33f028357b0052d8
  have hBridge52 : q11EdgeS002G003082F03AtanSeries.hi = N3.frac (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b80d10f03a8bea6f
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanH0) - ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanP6) / (13 : Rat))) = q11EdgeS002G003082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanH0) + ((q11EdgeS002G003082F03AtanDown * q11EdgeS002G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F03AtanUp - q11EdgeS002G003082F03AtanDown)) = q11EdgeS002G003082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_43797d427d44b426 : q11EdgeS002G003082F03AtanShifted.lo = N3.frac (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab5c03ee21f264be : q11EdgeS002G003082F03AtanShifted.hi = N3.frac (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanShifted_exact : atanS q11EdgeS002G003082F03AtanReduced = q11EdgeS002G003082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082F03AtanReduced q11EdgeS002G003082F03AtanRatio q11EdgeS002G003082F03AtanIndex q11EdgeS002G003082F03AtanSeries q11EdgeS002G003082F03AtanShifted
    q11EdgeS002G003082F03AtanIndex_exact q11EdgeS002G003082F03AtanRatio_exact q11EdgeS002G003082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F03AtanSeries.lo = N3.frac (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33f028357b0052d8
  have hBridge5 : q11EdgeS002G003082F03AtanSeries.hi = N3.frac (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b80d10f03a8bea6f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082F03AtanSeries.lo) = N3.frac (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082F03AtanSeries.hi) = N3.frac (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082F03AtanShifted.lo = N3.frac (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43797d427d44b426
  have hBridge17 : q11EdgeS002G003082F03AtanShifted.hi = N3.frac (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab5c03ee21f264be
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082F03AtanSeries.lo) = q11EdgeS002G003082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082F03AtanSeries.hi) = q11EdgeS002G003082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff6baad17b14b9dc : q11EdgeS002G003082F03AtanPositive.lo = N3.frac (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_611590eba2eb56f0 : q11EdgeS002G003082F03AtanPositive.hi = N3.frac (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F03AtanPositive_exact : atanP q11EdgeS002G003082F03AtanMagnitude = q11EdgeS002G003082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082F03AtanMagnitude q11EdgeS002G003082F03AtanReduced q11EdgeS002G003082F03AtanShifted q11EdgeS002G003082F03AtanPositive
    q11EdgeS002G003082F03AtanReduced_exact q11EdgeS002G003082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F03AtanMagnitude = N3.frac (2466740491855409281783) (61192046075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt7 : (1 : Int) * 61192046075000000000 < (2466740491855409281783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2405548445780409281782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082F03AtanShifted.lo = N3.frac (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43797d427d44b426
  have hBridge24 : q11EdgeS002G003082F03AtanShifted.hi = N3.frac (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab5c03ee21f264be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (766931865309308174971256990723825000569367347684081741368108947608422888742680682330223322270663439104278484881057158741129154880875809238647220050900221701929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F03AtanShifted.hi) = N3.frac (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (766931865281184342275051211392812107243842996498129161182694166549827548169955692332085782090896341343422137286657157068490307412143124882584292223407396475095 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F03AtanShifted.lo) = N3.frac (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082F03AtanPositive.lo = N3.frac (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff6baad17b14b9dc
  have hBridge46 : q11EdgeS002G003082F03AtanPositive.hi = N3.frac (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_611590eba2eb56f0
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F03AtanShifted.hi) = q11EdgeS002G003082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F03AtanShifted.lo) = q11EdgeS002G003082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082F03AtanValue_exact : atanI q11EdgeS002G003082F03AtanArgument = q11EdgeS002G003082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082F03AtanArgument q11EdgeS002G003082F03AtanMagnitude q11EdgeS002G003082F03AtanPositive q11EdgeS002G003082F03AtanValue
    q11EdgeS002G003082F03AtanMagnitude_exact q11EdgeS002G003082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F03AtanArgument = N3.frac (2466740491855409281783) (61192046075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt7 : (0 : Int) * 61192046075000000000 ≤ (2466740491855409281783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2466740491855409281783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F03AtanPositive.lo = N3.frac (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff6baad17b14b9dc
  have hBridge10 : q11EdgeS002G003082F03AtanPositive.hi = N3.frac (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_611590eba2eb56f0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699839005817 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2861205868251063013882925561949549811808975437927973477397208926263864686072349443761443827195317785846818649416886712267826796978994424833407286125861156800112748749737951232 rfl
  have hInt13 : (4559134273454196918746510897935996160905562070552719679199158624109049751414306140693780885520939895614691619311713452711817919233220317278723837810668570102545612944231936807 : Int) * 1099511627776 < ((1699839005817 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87791730402571196811957035922434264422997381352223591448288267253942251108621862732894198981089269330415164313632155704377029443193725768336384379407681599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G003082F03AtanPositive.lo) = N3.frac (1699839005817) 1099511627776 := root129_rdn_cert (1699839005817 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699839005819 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2861205885135381679983523012344124508790348117320765890394265295426508441584102976128825920669376300628123543900718050191963191357103642753354544485172242105878453218101428223 rfl
  have hInt17 : (4559134273456879016453383664872422757607298922429289737918923871225717778973187117681394938916005280116605328675765043811281859247301062211013343559628725907857073301152812249 : Int) * 1099511627776 ≤ (1699839005819 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87791713518252530711359585527859567441624701959431178451231898091298495596868330365512105507030754549110269829800817780240635065084507848389126020096596294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G003082F03AtanPositive.hi) = N3.frac (1699839005819) 1099511627776 := root129_rup_cert (1699839005819 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082F03AtanValue.lo = N3.frac (1699839005817) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G003082F03AtanValue.hi = N3.frac (1699839005819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699839005817 : Int) * 1099511627776 = (1699839005817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082F03AtanPositive.lo) = q11EdgeS002G003082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699839005819 : Int) * 1099511627776 = (1699839005819 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082F03AtanPositive.hi) = q11EdgeS002G003082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082F03 : EV := ⟨⟨((2634937151649 : Rat) / 549755813888), ((5269874303305 : Rat) / 1099511627776)⟩, ⟨((975579938567 : Rat) / 549755813888), ((1951159877135 : Rat) / 1099511627776)⟩, ⟨((1699839005817 : Rat) / 1099511627776), ((1699839005819 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G003082F03AtU_exact : edge q11EdgeS002G003082F03U q11EdgeS002G003082Y = q11EdgeS002G003082F03 := by
  refine q11Edge082_exact q11EdgeS002G003082F03U q11EdgeS002G003082Y q11EdgeS002G003082F03LogArgument q11EdgeS002G003082F03AtanArgument q11EdgeS002G003082F03LogValue q11EdgeS002G003082F03AtanValue q11EdgeS002G003082F03
    q11EdgeS002G003082F03LogArgument_exact q11EdgeS002G003082F03AtanArgument_exact q11EdgeS002G003082F03LogValue_exact q11EdgeS002G003082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F03U = N3.frac (7400221475566227845349) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (7400221475566227845349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7400221475566227845349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082F03LogValue.lo = N3.frac (975579938567) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G003082F03LogValue.hi = N3.frac (1951159877135) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975579938567 : Int) * (549755813888 : Int) = (975579938567 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.lo) = N3.frac (975579938567) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1951159877135 : Int) * (1099511627776 : Int) = (1951159877135 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.hi) = N3.frac (1951159877135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082F03AtanValue.lo = N3.frac (1699839005817) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G003082F03AtanValue.hi = N3.frac (1699839005819) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975579938567 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425824124679 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.lo) - (1 : Rat)) = N3.frac (425824124679) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7400221475566227845349 : Int) * (425824124679 : Int) * (690021087234698159521729085440000 : Int) = (3151192832263726758139614106267971 : Int) * 1255141045903107005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.lo) - (1 : Rat))) = N3.frac (3151192832263726758139614106267971) (690021087234698159521729085440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (1699839005817 : Int) * (4312631795216863497010806784 : Int) = (975155875912838034546328125 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082F03AtanValue.lo) = N3.frac (975155875912838034546328125) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3151192832263726758139614106267971 : Int) * 4312631795216863497010806784 + (975155875912838034546328125 : Int) * 690021087234698159521729085440000) * (690021087234698159521729085440000 : Int) = (3307217772409780843667026606267971 : Int) * 690021087234698159521729085440000 * 4312631795216863497010806784 := rfl
  have hBridge57 : ((q11EdgeS002G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F03AtanValue.lo)) = N3.frac (3307217772409780843667026606267971) (690021087234698159521729085440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1951159877135 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851648249359 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.hi) - (1 : Rat)) = N3.frac (851648249359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7400221475566227845349 : Int) * (851648249359 : Int) * (1380042174469396319043458170880000 : Int) = (6302385664534853737754794440381291 : Int) * 1255141045903107005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.hi) - (1 : Rat))) = N3.frac (6302385664534853737754794440381291) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (1699839005819 : Int) * (4312631795216863497010806784 : Int) = (975155875913985385410234375 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082F03AtanValue.hi) = N3.frac (975155875913985385410234375) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6302385664534853737754794440381291 : Int) * 4312631795216863497010806784 + (975155875913985385410234375 : Int) * 1380042174469396319043458170880000) * (1380042174469396319043458170880000 : Int) = (6614435544827329061086069440381291 : Int) * 1380042174469396319043458170880000 * 4312631795216863497010806784 := rfl
  have hBridge77 : ((q11EdgeS002G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F03AtanValue.hi)) = N3.frac (6614435544827329061086069440381291) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690021087234698159521729085440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5269874303298 : Int) * 690021087234698159521729085440000 ≤ (3307217772409780843667026606267971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111392702860075770175122881642496 rfl
  have hInt80 : (3307217772409780843667026606267971 : Int) * 1099511627776 < ((5269874303298 : Int)+1) * 690021087234698159521729085440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578628384374622389346606203797503 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F03AtanValue.lo))) = N3.frac (5269874303298) 1099511627776 := root129_rdn_cert (5269874303298 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1380042174469396319043458170880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5269874303305 : Int)-1) * 1380042174469396319043458170880000 < (6614435544827329061086069440381291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482850116527712866296472918818815 rfl
  have hInt84 : (6614435544827329061086069440381291 : Int) * 1099511627776 ≤ (5269874303305 : Int) * 1380042174469396319043458170880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897192057941683452746985252061184 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F03AtanValue.hi))) = N3.frac (5269874303305) 1099511627776 := root129_rup_cert (5269874303305 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082F03.g.lo = N3.frac (2634937151649) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5269874303298 : Int) * 549755813888 = (2634937151649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F03AtanValue.lo))) = q11EdgeS002G003082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082F03.g.hi = N3.frac (5269874303305) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5269874303305 : Int) * 1099511627776 = (5269874303305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F03AtanValue.hi))) = q11EdgeS002G003082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082F03.l.lo = N3.frac (975579938567) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975579938567 : Int) * 549755813888 = (975579938567 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.lo) = q11EdgeS002G003082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082F03.l.hi = N3.frac (1951159877135) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1951159877135 : Int) * 1099511627776 = (1951159877135 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F03LogValue.hi) = q11EdgeS002G003082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082F03.a.lo = N3.frac (1699839005817) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1699839005817 : Int) * 1099511627776 = (1699839005817 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G003082F03AtanValue.lo = q11EdgeS002G003082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082F03.a.hi = N3.frac (1699839005819) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1699839005819 : Int) * 1099511627776 = (1699839005819 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G003082F03AtanValue.hi = q11EdgeS002G003082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082F03_exact : edge (q11EdgeS002G003082X + frequencyEdge 3) q11EdgeS002G003082Y = q11EdgeS002G003082F03 := by
  rw [q11EdgeS002G003082F03U_exact]
  exact q11EdgeS002G003082F03AtU_exact

end Li2Lean.P0.Q11Data
end
