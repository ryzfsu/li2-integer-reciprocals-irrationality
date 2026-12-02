/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082F03U : Rat := ((29538408550976235325749 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082F03LogArgument : Rat := ((872567742543322147120388128919140256142411001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082F03AtanArgument : Rat := ((29538408550976235325749 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082F03U_exact : q11EdgeS000G025082X + frequencyEdge 3 = q11EdgeS000G025082F03U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 2 + (7 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (29538408550976235325749 : Int) * 5001913114507205005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G025082X + frequencyEdge 3) = N3.frac (29538408550976235325749) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082F03U = N3.frac (29538408550976235325749) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29538408550976235325749 : Int) * 5001913114507205005000 = (29538408550976235325749 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X + frequencyEdge 3) = q11EdgeS000G025082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082F03LogArgument_exact : q11EdgeS000G025082F03U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082F03LogArgument := by
  have hBridge1 : q11EdgeS000G025082F03U = N3.frac (29538408550976235325749) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29538408550976235325749 : Int) * (29538408550976235325749 : Int) * (25019134805079167728249128057097050025000000 : Int) = (872517579724385978286785628919140256142411001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082F03U * q11EdgeS000G025082F03U) = N3.frac (872517579724385978286785628919140256142411001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03U ^ 2) = (q11EdgeS000G025082F03U * q11EdgeS000G025082F03U) := pow_two q11EdgeS000G025082F03U
  have hBridge8 : (q11EdgeS000G025082F03U ^ 2) = N3.frac (872517579724385978286785628919140256142411001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((872517579724385978286785628919140256142411001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (872567742543322147120388128919140256142411001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082F03U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (872567742543322147120388128919140256142411001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082F03LogArgument = N3.frac (872567742543322147120388128919140256142411001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872567742543322147120388128919140256142411001 : Int) * 25019134805079167728249128057097050025000000 = (872567742543322147120388128919140256142411001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082F03U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082F03AtanArgument_exact : q11EdgeS000G025082F03U / q11EdgeS000G025082Y = q11EdgeS000G025082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G025082F03U = N3.frac (29538408550976235325749) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29538408550976235325749 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (29538408550976235325749 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082F03U / q11EdgeS000G025082Y) = N3.frac (29538408550976235325749) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082F03AtanArgument = N3.frac (29538408550976235325749) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29538408550976235325749 : Int) * 223970576050000000000 = (29538408550976235325749 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082F03U / q11EdgeS000G025082Y) = q11EdgeS000G025082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082F03LogK : Int := 5
def q11EdgeS000G025082F03LogDown : Rat := ((1198330780649 : Rat) / 1099511627776)
def q11EdgeS000G025082F03LogUp : Rat := ((599165390325 : Rat) / 549755813888)
def q11EdgeS000G025082F03LogY : Rat := ((98819152873 : Rat) / 2297842408425)
theorem q11EdgeS000G025082F03LogK_exact : logRed q11EdgeS000G025082F03LogArgument = q11EdgeS000G025082F03LogK := by
  have hBridge1 : q11EdgeS000G025082F03LogArgument = N3.frac (872567742543322147120388128919140256142411001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5183711868648371100519144365534607478589001 : Int) * 872567742543322147120388128919140256142411001 + (-180787217402229537744692663886014420675712068 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082F03LogArgument.num = (872567742543322147120388128919140256142411001 : Int) ∧ q11EdgeS000G025082F03LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (5183711868648371100519144365534607478589001) (-180787217402229537744692663886014420675712068) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872567742543322147120388128919140256142411001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872567742543322147120388128919140256142411001 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872567742543322147120388128919140256142411001 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800612313762533367303972097827105600800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872567742543322147120388128919140256142411001 : Int) * 1 * (800612313762533367303972097827105600800000000 : Int) = (872567742543322147120388128919140256142411001 : Int) * 25019134805079167728249128057097050025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082F03LogArgument / pow2z (5 : Int)) = N3.frac (872567742543322147120388128919140256142411001) (800612313762533367303972097827105600800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800612313762533367303972097827105600800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800612313762533367303972097827105600799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872567742543322147120388128919140256142411001 : Int) * 3 ≤ (4 : Int) * 800612313762533367303972097827105600800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584746027420167027854724004551001634772766997 rfl
  have hBridge42 : (q11EdgeS000G025082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800612313762533367303972097827105600800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800612313762533367303972097827105600799999999 rfl
  have hInt45 : (2 : Int) * 800612313762533367303972097827105600800000000 ≤ (872567742543322147120388128919140256142411001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016478600104899706753220191103209566827233003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G025082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872567742543322147120388128919140256142411001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G025082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G025082F03LogDown_exact : rdn (q11EdgeS000G025082F03LogArgument / pow2z q11EdgeS000G025082F03LogK) = q11EdgeS000G025082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogArgument = N3.frac (872567742543322147120388128919140256142411001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800612313762533367303972097827105600800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872567742543322147120388128919140256142411001 : Int) * 1 * (800612313762533367303972097827105600800000000 : Int) = (872567742543322147120388128919140256142411001 : Int) * 25019134805079167728249128057097050025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F03LogArgument / pow2z q11EdgeS000G025082F03LogK) = N3.frac (872567742543322147120388128919140256142411001) (800612313762533367303972097827105600800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800612313762533367303972097827105600800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198330780649 : Int) * 800612313762533367303972097827105600800000000 ≤ (872567742543322147120388128919140256142411001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379083729809766197121191274767743259519563776 rfl
  have hInt18 : (872567742543322147120388128919140256142411001 : Int) * 1099511627776 < ((1198330780649 : Int)+1) * 800612313762533367303972097827105600800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421528583952767170182780823059362341280436223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082F03LogArgument / pow2z q11EdgeS000G025082F03LogK)) = N3.frac (1198330780649) 1099511627776 := root129_rdn_cert (1198330780649 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F03LogDown = N3.frac (1198330780649) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198330780649 : Int) * 1099511627776 = (1198330780649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082F03LogArgument / pow2z q11EdgeS000G025082F03LogK)) = q11EdgeS000G025082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F03LogUp_exact : rup (q11EdgeS000G025082F03LogArgument / pow2z q11EdgeS000G025082F03LogK) = q11EdgeS000G025082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogArgument = N3.frac (872567742543322147120388128919140256142411001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800612313762533367303972097827105600800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872567742543322147120388128919140256142411001 : Int) * 1 * (800612313762533367303972097827105600800000000 : Int) = (872567742543322147120388128919140256142411001 : Int) * 25019134805079167728249128057097050025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F03LogArgument / pow2z q11EdgeS000G025082F03LogK) = N3.frac (872567742543322147120388128919140256142411001) (800612313762533367303972097827105600800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800612313762533367303972097827105600800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198330780650 : Int)-1) * 800612313762533367303972097827105600800000000 < (872567742543322147120388128919140256142411001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379083729809766197121191274767743259519563775 rfl
  have hInt18 : (872567742543322147120388128919140256142411001 : Int) * 1099511627776 ≤ (1198330780650 : Int) * 800612313762533367303972097827105600800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421528583952767170182780823059362341280436224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082F03LogArgument / pow2z q11EdgeS000G025082F03LogK)) = N3.frac (1198330780650) 1099511627776 := root129_rup_cert (1198330780650 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F03LogUp = N3.frac (599165390325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198330780650 : Int) * 549755813888 = (599165390325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082F03LogArgument / pow2z q11EdgeS000G025082F03LogK)) = q11EdgeS000G025082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F03LogY_exact : logCoordinate q11EdgeS000G025082F03LogDown = q11EdgeS000G025082F03LogY := by
  have hBridge1 : q11EdgeS000G025082F03LogDown = N3.frac (1198330780649) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198330780649 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98819152873 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082F03LogDown - (1 : Rat)) = N3.frac (98819152873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198330780649 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297842408425 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082F03LogDown + (1 : Rat)) = N3.frac (2297842408425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98819152873 : Int) * 1099511627776 * (2297842408425 : Int) = (98819152873 : Int) * 1099511627776 * (2297842408425 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082F03LogDown - (1 : Rat)) / (q11EdgeS000G025082F03LogDown + (1 : Rat))) = N3.frac (98819152873) (2297842408425) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082F03LogDown = ((q11EdgeS000G025082F03LogDown - (1 : Rat)) / (q11EdgeS000G025082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082F03LogDown = N3.frac (98819152873) (2297842408425) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt23 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98819152873 : Int) * 2297842408425 = (98819152873 : Int) * 2297842408425 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082F03LogDown = q11EdgeS000G025082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082F03LogH0 : Rat := ((15057115581901506939912423961738219677914201750184219022736054973108129278769833366414751582622994486996095266532531041334508 : Rat) / 15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625)
def q11EdgeS000G025082F03LogH1 : Rat := ((951030381996823585769343669274187283022104647004063724011539967406803851077894341132308326886420627 : Rat) / 2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625)
def q11EdgeS000G025082F03LogH2 : Rat := ((108092866205981885904813253277463334546997757135579065732881341748676302688 : Rat) / 539750275775678182305693532479323237387918769672415997319787023201416015625)
def q11EdgeS000G025082F03LogH3 : Rat := ((102371154636005579468253835664689330378567082356829 : Rat) / 715567211254719809623377679040905353452444218359375)
def q11EdgeS000G025082F03LogH4 : Rat := ((2154398670307084656228668 : Rat) / 19360292357840149873595625)
def q11EdgeS000G025082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F03LogP1 : Rat := ((9765224974537344154129 : Rat) / 5280079733956404510980625)
def q11EdgeS000G025082F03LogP2 : Rat := ((95359618803327873783355570775268610507748641 : Rat) / 27879241996937135439871857624970338446199125390625)
def q11EdgeS000G025082F03LogP3 : Rat := ((931208131100618281083481784805042851066022553873811688698294288689 : Rat) / 147204620666094049719734599767088155651250573547022544723578279054931640625)
def q11EdgeS000G025082F03LogP4 : Rat := ((9093456898316002990801676771890015651660330921915476762193456613176006532726702437346881 : Rat) / 777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625)
def q11EdgeS000G025082F03LogP5 : Rat := ((88799652408314326854769358885572643195430455828755448828949096147586395081435665344372640719333736389901421649 : Rat) / 4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625)
def q11EdgeS000G025082F03LogP6 : Rat := ((867148583427906283954487494089890853802964311998797882168380262200929250749290227005156475180171363352898372761803707679676473338721 : Rat) / 21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625)
theorem q11EdgeS000G025082F03LogH6_exact : hsum (q11EdgeS000G025082F03LogY ^ 2) 6 0 = q11EdgeS000G025082F03LogH6 := by
  have hBridge1 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt2 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge6 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge8 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082F03LogH5_exact : hsum (q11EdgeS000G025082F03LogY ^ 2) 5 1 = q11EdgeS000G025082F03LogH5 := by
  have hBridge1 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt2 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge6 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge8 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9765224974537344154129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5280079733956404510980625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH6)) = q11EdgeS000G025082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 5 0 q11EdgeS000G025082F03LogH6 q11EdgeS000G025082F03LogH5 q11EdgeS000G025082F03LogH6_exact hBridge32
theorem q11EdgeS000G025082F03LogH4_exact : hsum (q11EdgeS000G025082F03LogY ^ 2) 4 2 = q11EdgeS000G025082F03LogH4 := by
  have hBridge1 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt2 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge6 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge8 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogH4 = N3.frac (2154398670307084656228668) (19360292357840149873595625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58080877073520449620786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9765224974537344154129 : Int) * (1 : Int) * (58080877073520449620786875 : Int) = (9765224974537344154129 : Int) * 5280079733956404510980625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH5) = N3.frac (9765224974537344154129) (58080877073520449620786875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58080877073520449620786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19360292357840149873595625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58080877073520449620786875 + (9765224974537344154129 : Int) * 9) * (19360292357840149873595625 : Int) = (2154398670307084656228668 : Int) * 9 * 58080877073520449620786875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH5)) = N3.frac (2154398670307084656228668) (19360292357840149873595625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19360292357840149873595625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19360292357840149873595625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2154398670307084656228668 : Int) * 19360292357840149873595625 = (2154398670307084656228668 : Int) * 19360292357840149873595625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH5)) = q11EdgeS000G025082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 4 1 q11EdgeS000G025082F03LogH5 q11EdgeS000G025082F03LogH4 q11EdgeS000G025082F03LogH5_exact hBridge32
theorem q11EdgeS000G025082F03LogH3_exact : hsum (q11EdgeS000G025082F03LogY ^ 2) 3 3 = q11EdgeS000G025082F03LogH3 := by
  have hBridge1 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt2 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge6 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge8 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogH3 = N3.frac (102371154636005579468253835664689330378567082356829) (715567211254719809623377679040905353452444218359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F03LogH4 = N3.frac (2154398670307084656228668) (19360292357840149873595625) := rfl
  have hInt19 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19360292357840149873595625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102223887322102829946196811291557907636063459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9765224974537344154129 : Int) * (2154398670307084656228668 : Int) * (102223887322102829946196811291557907636063459765625 : Int) = (21038187700392788865289196161631820357660370172 : Int) * 5280079733956404510980625 * 19360292357840149873595625 := rfl
  have hBridge23 : ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH4) = N3.frac (21038187700392788865289196161631820357660370172) (102223887322102829946196811291557907636063459765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102223887322102829946196811291557907636063459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (715567211254719809623377679040905353452444218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102223887322102829946196811291557907636063459765625 + (21038187700392788865289196161631820357660370172 : Int) * 7) * (715567211254719809623377679040905353452444218359375 : Int) = (102371154636005579468253835664689330378567082356829 : Int) * 7 * 102223887322102829946196811291557907636063459765625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH4)) = N3.frac (102371154636005579468253835664689330378567082356829) (715567211254719809623377679040905353452444218359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (715567211254719809623377679040905353452444218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (715567211254719809623377679040905353452444218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102371154636005579468253835664689330378567082356829 : Int) * 715567211254719809623377679040905353452444218359375 = (102371154636005579468253835664689330378567082356829 : Int) * 715567211254719809623377679040905353452444218359375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH4)) = q11EdgeS000G025082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 3 2 q11EdgeS000G025082F03LogH4 q11EdgeS000G025082F03LogH3 q11EdgeS000G025082F03LogH4_exact hBridge32
theorem q11EdgeS000G025082F03LogH2_exact : hsum (q11EdgeS000G025082F03LogY ^ 2) 2 4 = q11EdgeS000G025082F03LogH2 := by
  have hBridge1 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt2 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge6 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge8 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogH2 = N3.frac (108092866205981885904813253277463334546997757135579065732881341748676302688) (539750275775678182305693532479323237387918769672415997319787023201416015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F03LogH3 = N3.frac (102371154636005579468253835664689330378567082356829) (715567211254719809623377679040905353452444218359375) := rfl
  have hInt19 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (715567211254719809623377679040905353452444218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (539750275775678182305693532479323237387918769672415997319787023201416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9765224974537344154129 : Int) * (102371154636005579468253835664689330378567082356829 : Int) * (539750275775678182305693532479323237387918769672415997319787023201416015625 : Int) = (142811050846249443674546781598687069414003201095866268923937108393099563 : Int) * 5280079733956404510980625 * 715567211254719809623377679040905353452444218359375 := rfl
  have hBridge23 : ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH3) = N3.frac (142811050846249443674546781598687069414003201095866268923937108393099563) (539750275775678182305693532479323237387918769672415997319787023201416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (539750275775678182305693532479323237387918769672415997319787023201416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539750275775678182305693532479323237387918769672415997319787023201416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 539750275775678182305693532479323237387918769672415997319787023201416015625 + (142811050846249443674546781598687069414003201095866268923937108393099563 : Int) * 5) * (539750275775678182305693532479323237387918769672415997319787023201416015625 : Int) = (108092866205981885904813253277463334546997757135579065732881341748676302688 : Int) * 5 * 539750275775678182305693532479323237387918769672415997319787023201416015625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH3)) = N3.frac (108092866205981885904813253277463334546997757135579065732881341748676302688) (539750275775678182305693532479323237387918769672415997319787023201416015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539750275775678182305693532479323237387918769672415997319787023201416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539750275775678182305693532479323237387918769672415997319787023201416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108092866205981885904813253277463334546997757135579065732881341748676302688 : Int) * 539750275775678182305693532479323237387918769672415997319787023201416015625 = (108092866205981885904813253277463334546997757135579065732881341748676302688 : Int) * 539750275775678182305693532479323237387918769672415997319787023201416015625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH3)) = q11EdgeS000G025082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 2 3 q11EdgeS000G025082F03LogH3 q11EdgeS000G025082F03LogH2 q11EdgeS000G025082F03LogH3_exact hBridge32
theorem q11EdgeS000G025082F03LogH1_exact : hsum (q11EdgeS000G025082F03LogY ^ 2) 1 5 = q11EdgeS000G025082F03LogH1 := by
  have hBridge1 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt2 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge6 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge8 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogH1 = N3.frac (951030381996823585769343669274187283022104647004063724011539967406803851077894341132308326886420627) (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F03LogH2 = N3.frac (108092866205981885904813253277463334546997757135579065732881341748676302688) (539750275775678182305693532479323237387918769672415997319787023201416015625) := rfl
  have hInt19 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (539750275775678182305693532479323237387918769672415997319787023201416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9765224974537344154129 : Int) * (108092866205981885904813253277463334546997757135579065732881341748676302688 : Int) * (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 : Int) = (1055551156643978010188133473672690371279746647143311649850798398469637876494709971685310528998752 : Int) * 5280079733956404510980625 * 539750275775678182305693532479323237387918769672415997319787023201416015625 := rfl
  have hBridge23 : ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH2) = N3.frac (1055551156643978010188133473672690371279746647143311649850798398469637876494709971685310528998752) (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 + (1055551156643978010188133473672690371279746647143311649850798398469637876494709971685310528998752 : Int) * 3) * (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 : Int) = (951030381996823585769343669274187283022104647004063724011539967406803851077894341132308326886420627 : Int) * 3 * 2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH2)) = N3.frac (951030381996823585769343669274187283022104647004063724011539967406803851077894341132308326886420627) (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (951030381996823585769343669274187283022104647004063724011539967406803851077894341132308326886420627 : Int) * 2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 = (951030381996823585769343669274187283022104647004063724011539967406803851077894341132308326886420627 : Int) * 2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH2)) = q11EdgeS000G025082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 1 4 q11EdgeS000G025082F03LogH2 q11EdgeS000G025082F03LogH1 q11EdgeS000G025082F03LogH2_exact hBridge32
theorem q11EdgeS000G025082F03LogH0_exact : hsum (q11EdgeS000G025082F03LogY ^ 2) 0 6 = q11EdgeS000G025082F03LogH0 := by
  have hBridge1 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt2 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge6 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge8 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F03LogH0 = N3.frac (15057115581901506939912423961738219677914201750184219022736054973108129278769833366414751582622994486996095266532531041334508) (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F03LogH1 = N3.frac (951030381996823585769343669274187283022104647004063724011539967406803851077894341132308326886420627) (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625) := rfl
  have hInt19 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9765224974537344154129 : Int) * (951030381996823585769343669274187283022104647004063724011539967406803851077894341132308326886420627 : Int) * (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 : Int) = (9287025637819172284592088722445154765386301785934978901558652309724661634486115884355363531605606358233145618071812818883 : Int) * 5280079733956404510980625 * 2849924492520538823277466607401543777952474701070761237085067507025002639604198893481869049072265625 := rfl
  have hBridge23 : ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH1) = N3.frac (9287025637819172284592088722445154765386301785934978901558652309724661634486115884355363531605606358233145618071812818883) (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 + (9287025637819172284592088722445154765386301785934978901558652309724661634486115884355363531605606358233145618071812818883 : Int) * 1) * (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 : Int) = (15057115581901506939912423961738219677914201750184219022736054973108129278769833366414751582622994486996095266532531041334508 : Int) * 1 * 15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH1)) = N3.frac (15057115581901506939912423961738219677914201750184219022736054973108129278769833366414751582622994486996095266532531041334508) (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15057115581901506939912423961738219677914201750184219022736054973108129278769833366414751582622994486996095266532531041334508 : Int) * 15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 = (15057115581901506939912423961738219677914201750184219022736054973108129278769833366414751582622994486996095266532531041334508 : Int) * 15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F03LogY ^ 2) * q11EdgeS000G025082F03LogH1)) = q11EdgeS000G025082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 0 5 q11EdgeS000G025082F03LogH1 q11EdgeS000G025082F03LogH0 q11EdgeS000G025082F03LogH1_exact hBridge32
theorem q11EdgeS000G025082F03LogP0_exact : (q11EdgeS000G025082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F03LogP0 := by
  have hBridge1 : q11EdgeS000G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082F03LogP1_exact : (q11EdgeS000G025082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F03LogP1 := by
  have hBridge1 : q11EdgeS000G025082F03LogP1 = N3.frac (9765224974537344154129) (5280079733956404510980625) := rfl
  have hBridge2 : q11EdgeS000G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt4 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge8 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge10 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9765224974537344154129 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 1 * 5280079733956404510980625 := rfl
  have hBridge15 : (q11EdgeS000G025082F03LogP0 * (q11EdgeS000G025082F03LogY ^ 2)) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9765224974537344154129 : Int) * 5280079733956404510980625 = (9765224974537344154129 : Int) * 5280079733956404510980625 := rfl
  have hBridge19 : (q11EdgeS000G025082F03LogP0 * (q11EdgeS000G025082F03LogY ^ 2)) = q11EdgeS000G025082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 0 q11EdgeS000G025082F03LogP0 q11EdgeS000G025082F03LogP1 q11EdgeS000G025082F03LogP0_exact hBridge19
theorem q11EdgeS000G025082F03LogP2_exact : (q11EdgeS000G025082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F03LogP2 := by
  have hBridge1 : q11EdgeS000G025082F03LogP2 = N3.frac (95359618803327873783355570775268610507748641) (27879241996937135439871857624970338446199125390625) := rfl
  have hBridge2 : q11EdgeS000G025082F03LogP1 = N3.frac (9765224974537344154129) (5280079733956404510980625) := rfl
  have hBridge3 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt4 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge8 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge10 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge9.trans hBridge8
  have hInt11 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27879241996937135439871857624970338446199125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9765224974537344154129 : Int) * (9765224974537344154129 : Int) * (27879241996937135439871857624970338446199125390625 : Int) = (95359618803327873783355570775268610507748641 : Int) * 5280079733956404510980625 * 5280079733956404510980625 := rfl
  have hBridge15 : (q11EdgeS000G025082F03LogP1 * (q11EdgeS000G025082F03LogY ^ 2)) = N3.frac (95359618803327873783355570775268610507748641) (27879241996937135439871857624970338446199125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27879241996937135439871857624970338446199125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27879241996937135439871857624970338446199125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95359618803327873783355570775268610507748641 : Int) * 27879241996937135439871857624970338446199125390625 = (95359618803327873783355570775268610507748641 : Int) * 27879241996937135439871857624970338446199125390625 := rfl
  have hBridge19 : (q11EdgeS000G025082F03LogP1 * (q11EdgeS000G025082F03LogY ^ 2)) = q11EdgeS000G025082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 1 q11EdgeS000G025082F03LogP1 q11EdgeS000G025082F03LogP2 q11EdgeS000G025082F03LogP1_exact hBridge19
theorem q11EdgeS000G025082F03LogP3_exact : (q11EdgeS000G025082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F03LogP3 := by
  have hBridge1 : q11EdgeS000G025082F03LogP3 = N3.frac (931208131100618281083481784805042851066022553873811688698294288689) (147204620666094049719734599767088155651250573547022544723578279054931640625) := rfl
  have hBridge2 : q11EdgeS000G025082F03LogP2 = N3.frac (95359618803327873783355570775268610507748641) (27879241996937135439871857624970338446199125390625) := rfl
  have hBridge3 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt4 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge8 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge10 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge9.trans hBridge8
  have hInt11 : (27879241996937135439871857624970338446199125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147204620666094049719734599767088155651250573547022544723578279054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95359618803327873783355570775268610507748641 : Int) * (9765224974537344154129 : Int) * (147204620666094049719734599767088155651250573547022544723578279054931640625 : Int) = (931208131100618281083481784805042851066022553873811688698294288689 : Int) * 27879241996937135439871857624970338446199125390625 * 5280079733956404510980625 := rfl
  have hBridge15 : (q11EdgeS000G025082F03LogP2 * (q11EdgeS000G025082F03LogY ^ 2)) = N3.frac (931208131100618281083481784805042851066022553873811688698294288689) (147204620666094049719734599767088155651250573547022544723578279054931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147204620666094049719734599767088155651250573547022544723578279054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147204620666094049719734599767088155651250573547022544723578279054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (931208131100618281083481784805042851066022553873811688698294288689 : Int) * 147204620666094049719734599767088155651250573547022544723578279054931640625 = (931208131100618281083481784805042851066022553873811688698294288689 : Int) * 147204620666094049719734599767088155651250573547022544723578279054931640625 := rfl
  have hBridge19 : (q11EdgeS000G025082F03LogP2 * (q11EdgeS000G025082F03LogY ^ 2)) = q11EdgeS000G025082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 2 q11EdgeS000G025082F03LogP2 q11EdgeS000G025082F03LogP3 q11EdgeS000G025082F03LogP2_exact hBridge19
theorem q11EdgeS000G025082F03LogP4_exact : (q11EdgeS000G025082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F03LogP4 := by
  have hBridge1 : q11EdgeS000G025082F03LogP4 = N3.frac (9093456898316002990801676771890015651660330921915476762193456613176006532726702437346881) (777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625) := rfl
  have hBridge2 : q11EdgeS000G025082F03LogP3 = N3.frac (931208131100618281083481784805042851066022553873811688698294288689) (147204620666094049719734599767088155651250573547022544723578279054931640625) := rfl
  have hBridge3 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt4 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge8 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge10 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge9.trans hBridge8
  have hInt11 : (147204620666094049719734599767088155651250573547022544723578279054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (931208131100618281083481784805042851066022553873811688698294288689 : Int) * (9765224974537344154129 : Int) * (777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625 : Int) = (9093456898316002990801676771890015651660330921915476762193456613176006532726702437346881 : Int) * 147204620666094049719734599767088155651250573547022544723578279054931640625 * 5280079733956404510980625 := rfl
  have hBridge15 : (q11EdgeS000G025082F03LogP3 * (q11EdgeS000G025082F03LogY ^ 2)) = N3.frac (9093456898316002990801676771890015651660330921915476762193456613176006532726702437346881) (777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9093456898316002990801676771890015651660330921915476762193456613176006532726702437346881 : Int) * 777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625 = (9093456898316002990801676771890015651660330921915476762193456613176006532726702437346881 : Int) * 777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625 := rfl
  have hBridge19 : (q11EdgeS000G025082F03LogP3 * (q11EdgeS000G025082F03LogY ^ 2)) = q11EdgeS000G025082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 3 q11EdgeS000G025082F03LogP3 q11EdgeS000G025082F03LogP4 q11EdgeS000G025082F03LogP3_exact hBridge19
theorem q11EdgeS000G025082F03LogP5_exact : (q11EdgeS000G025082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F03LogP5 := by
  have hBridge1 : q11EdgeS000G025082F03LogP5 = N3.frac (88799652408314326854769358885572643195430455828755448828949096147586395081435665344372640719333736389901421649) (4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625) := rfl
  have hBridge2 : q11EdgeS000G025082F03LogP4 = N3.frac (9093456898316002990801676771890015651660330921915476762193456613176006532726702437346881) (777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625) := rfl
  have hBridge3 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt4 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge8 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge10 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge9.trans hBridge8
  have hInt11 : (777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9093456898316002990801676771890015651660330921915476762193456613176006532726702437346881 : Int) * (9765224974537344154129 : Int) * (4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625 : Int) = (88799652408314326854769358885572643195430455828755448828949096147586395081435665344372640719333736389901421649 : Int) * 777252134323783315439309074745875575805220373019298519205018411006818901710236061858691558837890625 * 5280079733956404510980625 := rfl
  have hBridge15 : (q11EdgeS000G025082F03LogP4 * (q11EdgeS000G025082F03LogY ^ 2)) = N3.frac (88799652408314326854769358885572643195430455828755448828949096147586395081435665344372640719333736389901421649) (4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88799652408314326854769358885572643195430455828755448828949096147586395081435665344372640719333736389901421649 : Int) * 4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625 = (88799652408314326854769358885572643195430455828755448828949096147586395081435665344372640719333736389901421649 : Int) * 4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625 := rfl
  have hBridge19 : (q11EdgeS000G025082F03LogP4 * (q11EdgeS000G025082F03LogY ^ 2)) = q11EdgeS000G025082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 4 q11EdgeS000G025082F03LogP4 q11EdgeS000G025082F03LogP5 q11EdgeS000G025082F03LogP4_exact hBridge19
theorem q11EdgeS000G025082F03LogP6_exact : (q11EdgeS000G025082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F03LogP6 := by
  have hBridge1 : q11EdgeS000G025082F03LogP6 = N3.frac (867148583427906283954487494089890853802964311998797882168380262200929250749290227005156475180171363352898372761803707679676473338721) (21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625) := rfl
  have hBridge2 : q11EdgeS000G025082F03LogP5 = N3.frac (88799652408314326854769358885572643195430455828755448828949096147586395081435665344372640719333736389901421649) (4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625) := rfl
  have hBridge3 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hInt4 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge8 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge10 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge9.trans hBridge8
  have hInt11 : (4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88799652408314326854769358885572643195430455828755448828949096147586395081435665344372640719333736389901421649 : Int) * (9765224974537344154129 : Int) * (21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625 : Int) = (867148583427906283954487494089890853802964311998797882168380262200929250749290227005156475180171363352898372761803707679676473338721 : Int) * 4103953242617369391171226874458847597222404213199532011954862632945019441036912886508289877934015149264871487522125244140625 * 5280079733956404510980625 := rfl
  have hBridge15 : (q11EdgeS000G025082F03LogP5 * (q11EdgeS000G025082F03LogY ^ 2)) = N3.frac (867148583427906283954487494089890853802964311998797882168380262200929250749290227005156475180171363352898372761803707679676473338721) (21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (867148583427906283954487494089890853802964311998797882168380262200929250749290227005156475180171363352898372761803707679676473338721 : Int) * 21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625 = (867148583427906283954487494089890853802964311998797882168380262200929250749290227005156475180171363352898372761803707679676473338721 : Int) * 21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625 := rfl
  have hBridge19 : (q11EdgeS000G025082F03LogP5 * (q11EdgeS000G025082F03LogY ^ 2)) = q11EdgeS000G025082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03LogY ^ 2) 5 q11EdgeS000G025082F03LogP5 q11EdgeS000G025082F03LogP6 q11EdgeS000G025082F03LogP5_exact hBridge19
def q11EdgeS000G025082F03LogPositive : QI := ⟨((61019448521 : Rat) / 17179869184), ((1952622352673 : Rat) / 549755813888)⟩
theorem q11EdgeS000G025082F03LogPositive_exact : logPos q11EdgeS000G025082F03LogArgument q11EdgeS000G025082F03LogK = q11EdgeS000G025082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082F03LogArgument q11EdgeS000G025082F03LogK q11EdgeS000G025082F03LogDown q11EdgeS000G025082F03LogUp q11EdgeS000G025082F03LogY q11EdgeS000G025082F03LogH0 q11EdgeS000G025082F03LogP6 q11EdgeS000G025082F03LogPositive
    q11EdgeS000G025082F03LogDown_exact q11EdgeS000G025082F03LogUp_exact q11EdgeS000G025082F03LogY_exact q11EdgeS000G025082F03LogH0_exact q11EdgeS000G025082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F03LogDown = N3.frac (1198330780649) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082F03LogUp = N3.frac (599165390325) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082F03LogY = N3.frac (98819152873) (2297842408425) := rfl
  have hBridge7 : q11EdgeS000G025082F03LogH0 = N3.frac (15057115581901506939912423961738219677914201750184219022736054973108129278769833366414751582622994486996095266532531041334508) (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625) := rfl
  have hBridge8 : q11EdgeS000G025082F03LogP6 = N3.frac (867148583427906283954487494089890853802964311998797882168380262200929250749290227005156475180171363352898372761803707679676473338721) (21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198330780649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198330780648 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297842408425 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297842408424 rfl
  have hInt15 : (0 : Int) * 2297842408425 ≤ (98819152873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98819152873 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G025082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98819152873 : Int) * (15057115581901506939912423961738219677914201750184219022736054973108129278769833366414751582622994486996095266532531041334508 : Int) * (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 : Int) = (1487931406514355366324276248706997433158660324529218495519868879116504131157803396816475560565540382535503348697549865601252627982241484 : Int) * 2297842408425 * 15047828556263687767627831873015774523148815448398284043834496320798404617135347250530396219091388880637862120914459228515625 := rfl
  have hBridge21 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0) = N3.frac (1487931406514355366324276248706997433158660324529218495519868879116504131157803396816475560565540382535503348697549865601252627982241484) (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1487931406514355366324276248706997433158660324529218495519868879116504131157803396816475560565540382535503348697549865601252627982241484 : Int) * (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 : Int) = (2975862813028710732648552497413994866317320649058436991039737758233008262315606793632951121131080765071006697395099731202505255964482968 : Int) * 1 * 34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) = N3.frac (2975862813028710732648552497413994866317320649058436991039737758233008262315606793632951121131080765071006697395099731202505255964482968) (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49792407510429552714864432470669959520830844830910764934262914380563788816331137429465872982294924198188120286765193215608738056867369231655146181583404541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98819152873 : Int) * (867148583427906283954487494089890853802964311998797882168380262200929250749290227005156475180171363352898372761803707679676473338721 : Int) * (49792407510429552714864432470669959520830844830910764934262914380563788816331137429465872982294924198188120286765193215608738056867369231655146181583404541015625 : Int) = (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433 : Int) * 2297842408425 * 21669200345448643390190559591168869964812693584801038348980837976703810871712320581816042771468906591924051122829425771659024975185453891754150390625 := rfl
  have hBridge31 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) = N3.frac (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433) (49792407510429552714864432470669959520830844830910764934262914380563788816331137429465872982294924198188120286765193215608738056867369231655146181583404541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297842408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98819152873 : Int) * (98819152873 : Int) * (5280079733956404510980625 : Int) = (9765224974537344154129 : Int) * 2297842408425 * 2297842408425 := rfl
  have hBridge36 : (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) = N3.frac (9765224974537344154129) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G025082F03LogY ^ 2) = (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogY) := pow_two q11EdgeS000G025082F03LogY
  have hBridge38 : (q11EdgeS000G025082F03LogY ^ 2) = N3.frac (9765224974537344154129) (5280079733956404510980625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5280079733956404510980625 - (9765224974537344154129 : Int) * 1) * (5280079733956404510980625 : Int) = (5270314508981867166826496 : Int) * 1 * 5280079733956404510980625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2)) = N3.frac (5270314508981867166826496) (5280079733956404510980625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49792407510429552714864432470669959520830844830910764934262914380563788816331137429465872982294924198188120286765193215608738056867369231655146181583404541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5280079733956404510980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49700319116719094756221151489586753933561074655041291020109999168275235423946099603849315640780480754330325252300929945786894046014598021120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5270314508981867166826496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433 : Int) * 5280079733956404510980625 * (49700319116719094756221151489586753933561074655041291020109999168275235423946099603849315640780480754330325252300929945786894046014598021120000000000000000000000 : Int) = (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433 : Int) * 49792407510429552714864432470669959520830844830910764934262914380563788816331137429465872982294924198188120286765193215608738056867369231655146181583404541015625 * (5270314508981867166826496 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))) = N3.frac (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433) (49700319116719094756221151489586753933561074655041291020109999168275235423946099603849315640780480754330325252300929945786894046014598021120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49700319116719094756221151489586753933561074655041291020109999168275235423946099603849315640780480754330325252300929945786894046014598021120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433 : Int) * (24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000 : Int) = (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433 : Int) * 1 * 49700319116719094756221151489586753933561074655041291020109999168275235423946099603849315640780480754330325252300929945786894046014598021120000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2)))) = N3.frac (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433) (24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G025082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G025082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G025082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G025082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((599165390325 : Int) * 1099511627776 - (1198330780649 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G025082F03LogUp - q11EdgeS000G025082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198330780649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198330780649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198330780649 : Int) = (1 : Int) * 1099511627776 * (1198330780649 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G025082F03LogUp - q11EdgeS000G025082F03LogDown) / q11EdgeS000G025082F03LogDown) = N3.frac (1) (1198330780649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2975862813028710732648552497413994866317320649058436991039737758233008262315606793632951121131080765071006697395099731202505255964482968 : Int) * 24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000 - (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433 : Int) * 34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625) * (273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 : Int) = (23525599440367210433258930708261187337204029410987614751439164935817927589673533942041131439070230834516396722594416267739069363386123262697106650272203702430429 : Int) * 34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 * 24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) = N3.frac (23525599440367210433258930708261187337204029410987614751439164935817927589673533942041131439070230834516396722594416267739069363386123262697106650272203702430429) (273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G025082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23525599440367210433258930708261187337204029410987614751439164935817927589673533942041131439070230834516396722594416267739069363386123262697106650272203702430429 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000) * (273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 : Int) = (970890591329160489013224717927128136887461449502843254971088454878439381258668934899441556805546439461810092275593271349193930076104160943775664721732346976824029 : Int) * 273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) + ((q11EdgeS000G025082F03LogK : Rat) * L2.lo)) = N3.frac (970890591329160489013224717927128136887461449502843254971088454878439381258668934899441556805546439461810092275593271349193930076104160943775664721732346976824029) (273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2975862813028710732648552497413994866317320649058436991039737758233008262315606793632951121131080765071006697395099731202505255964482968 : Int) * 24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000 + (85690888429367665448415846652835608285839623767972476110225809857229451072451460738667430680115184173506894145581619804416153534040579209295433 : Int) * 34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625) * (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Int) = (4705119888073442463691695230869965440470531154674199407982177566242480402928270160217811006600473417039974337025693616978148113236351791970496879832989261385991 : Int) * 34577538611291442919338148940151546098289030004633359315921907297880207484335926350357467506746470990663169946165159557058811187744140625 * 24850159558359547378110575744793376966780537327520645510054999584137617711973049801924657820390240377165162626150464972893447023007299010560000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) = N3.frac (4705119888073442463691695230869965440470531154674199407982177566242480402928270160217811006600473417039974337025693616978148113236351791970496879832989261385991) (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198330780649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4705119888073442463691695230869965440470531154674199407982177566242480402928270160217811006600473417039974337025693616978148113236351791970496879832989261385991 : Int) * 1198330780649 + (1 : Int) * 54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000) * (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Int) = (4705119888119064550607281484795302973602244061459782855664879801910704871080899168992236781485127485013358145722518767320436325484576387938496879832989261385991 : Int) * 54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 * 1198330780649 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) + ((q11EdgeS000G025082F03LogUp - q11EdgeS000G025082F03LogDown) / q11EdgeS000G025082F03LogDown)) = N3.frac (4705119888119064550607281484795302973602244061459782855664879801910704871080899168992236781485127485013358145722518767320436325484576387938496879832989261385991) (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G025082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4705119888119064550607281484795302973602244061459782855664879801910704871080899168992236781485127485013358145722518767320436325484576387938496879832989261385991 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000) * (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Int) = (194178118265877720266873790683710647904812944413023638046229323701037722705490584355897835649612072758293268492346582427760225256915839038856036411378098205380871 : Int) * 54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) + ((q11EdgeS000G025082F03LogUp - q11EdgeS000G025082F03LogDown) / q11EdgeS000G025082F03LogDown)) + ((q11EdgeS000G025082F03LogK : Rat) * L2.hi)) = N3.frac (194178118265877720266873790683710647904812944413023638046229323701037722705490584355897835649612072758293268492346582427760225256915839038856036411378098205380871) (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905244705344 : Int) * 273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 ≤ (970890591329160489013224717927128136887461449502843254971088454878439381258668934899441556805546439461810092275593271349193930076104160943775664721732346976824029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119067191449799169751253815289552776118691746538122999788524696917956641919884163988931232843189539511369844430594632277262014004876144809310907080620672500629504 rfl
  have hInt114 : (970890591329160489013224717927128136887461449502843254971088454878439381258668934899441556805546439461810092275593271349193930076104160943775664721732346976824029 : Int) * 1099511627776 < ((3905244705344 : Int)+1) * 273351755141955021159216333192727146634585910602727100610604995425513794831703547821171236024292644148816788887655114701827917253080289116160000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154284563692155851407962517903174370515894164064604100822080298507557152911819383832240003181103104637446944457060482424565903248204144306849092919379327499370495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) + ((q11EdgeS000G025082F03LogK : Rat) * L2.lo))) = N3.frac (3905244705344) 1099511627776 := root129_rdn_cert (3905244705344 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905244705346 : Int)-1) * 54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 < (194178118265877720266873790683710647904812944413023638046229323701037722705490584355897835649612072758293268492346582427760225256915839038856036411378098205380871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19305517168980835329584674411271848791923646673393052972464753740285962738473704964657229212986033611450498752774752879846890436273972022818325193505835262672895 rfl
  have hInt118 : (194178118265877720266873790683710647904812944413023638046229323701037722705490584355897835649612072758293268492346582427760225256915839038856036411378098205380871 : Int) * 1099511627776 ≤ (3905244705346 : Int) * 54670351028391004231843266638545429326917182120545420122120999085102758966340709564234247204858528829763357777531022940365583450616057823232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35364833859410168902258592227273580534993535447152367149656245344816796227867004599577017991872495218312859024756270060518693014342085800413674806494164737327104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) + ((q11EdgeS000G025082F03LogUp - q11EdgeS000G025082F03LogDown) / q11EdgeS000G025082F03LogDown)) + ((q11EdgeS000G025082F03LogK : Rat) * L2.hi))) = N3.frac (3905244705346) 1099511627776 := root129_rup_cert (3905244705346 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G025082F03LogPositive.lo = N3.frac (61019448521) (17179869184) := rfl
  have hBridge121 : q11EdgeS000G025082F03LogPositive.hi = N3.frac (1952622352673) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905244705344 : Int) * 17179869184 = (61019448521 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) + ((q11EdgeS000G025082F03LogK : Rat) * L2.lo))) = q11EdgeS000G025082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905244705346 : Int) * 549755813888 = (1952622352673 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F03LogY * q11EdgeS000G025082F03LogP6) / ((1 : Rat) - (q11EdgeS000G025082F03LogY ^ 2))))) + ((q11EdgeS000G025082F03LogUp - q11EdgeS000G025082F03LogDown) / q11EdgeS000G025082F03LogDown)) + ((q11EdgeS000G025082F03LogK : Rat) * L2.hi))) = q11EdgeS000G025082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G025082F03LogValue : QI := ⟨((61019448521 : Rat) / 17179869184), ((1952622352673 : Rat) / 549755813888)⟩
theorem q11EdgeS000G025082F03LogValue_exact : logI q11EdgeS000G025082F03LogArgument = q11EdgeS000G025082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082F03LogArgument q11EdgeS000G025082F03LogK q11EdgeS000G025082F03LogPositive q11EdgeS000G025082F03LogValue q11EdgeS000G025082F03LogK_exact q11EdgeS000G025082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F03LogArgument = N3.frac (872567742543322147120388128919140256142411001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (872567742543322147120388128919140256142411001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872567742543322147120388128919140256142411000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F03LogPositive.lo = N3.frac (61019448521) (17179869184) := rfl
  have hBridge10 : q11EdgeS000G025082F03LogPositive.hi = N3.frac (1952622352673) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G025082F03LogValue.lo = N3.frac (61019448521) (17179869184) := rfl
  have hBridge12 : q11EdgeS000G025082F03LogValue.hi = N3.frac (1952622352673) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (61019448521 : Int) * 17179869184 = (61019448521 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS000G025082F03LogPositive.lo = q11EdgeS000G025082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952622352673 : Int) * 549755813888 = (1952622352673 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G025082F03LogPositive.hi = q11EdgeS000G025082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082F03AtanMagnitude : Rat := ((29538408550976235325749 : Rat) / 223970576050000000000)
def q11EdgeS000G025082F03AtanReduced : Rat := ((223970576050000000000 : Rat) / 29538408550976235325749)
def q11EdgeS000G025082F03AtanRatio : Rat := ((223970576050000000000 : Rat) / 29538408550976235325749)
def q11EdgeS000G025082F03AtanDown : Rat := ((8336882883 : Rat) / 1099511627776)
def q11EdgeS000G025082F03AtanUp : Rat := ((2084220721 : Rat) / 274877906944)
def q11EdgeS000G025082F03AtanIndex : Nat := 0
theorem q11EdgeS000G025082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082F03AtanArgument = q11EdgeS000G025082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082F03AtanArgument = N3.frac (29538408550976235325749) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (29538408550976235325749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29538408550976235325749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082F03AtanMagnitude = N3.frac (29538408550976235325749) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29538408550976235325749 : Int) * 223970576050000000000 = (29538408550976235325749 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082F03AtanArgument = q11EdgeS000G025082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082F03AtanMagnitude = q11EdgeS000G025082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G025082F03AtanMagnitude = N3.frac (29538408550976235325749) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (29538408550976235325749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29314437974926235325748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (29538408550976235325749 : Int) = (223970576050000000000 : Int) * 1 * (29538408550976235325749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082F03AtanMagnitude) = N3.frac (223970576050000000000) (29538408550976235325749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082F03AtanReduced = N3.frac (223970576050000000000) (29538408550976235325749) := rfl
  have hInt14 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 29538408550976235325749 = (223970576050000000000 : Int) * 29538408550976235325749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082F03AtanMagnitude) = q11EdgeS000G025082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082F03AtanIndex_exact : atIdx q11EdgeS000G025082F03AtanReduced = q11EdgeS000G025082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G025082F03AtanReduced = N3.frac (223970576050000000000) (29538408550976235325749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29538408550976235325749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29538408550976235325748 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 29538408550976235325749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27746643942576235325748 rfl
  have hBridge13 : q11EdgeS000G025082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082F03AtanIndex]
theorem q11EdgeS000G025082F03AtanRatio_exact : (q11EdgeS000G025082F03AtanReduced - (q11EdgeS000G025082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082F03AtanReduced * ((q11EdgeS000G025082F03AtanIndex : Rat) / 4)) = q11EdgeS000G025082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G025082F03AtanReduced = N3.frac (223970576050000000000) (29538408550976235325749) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 29538408550976235325749) * (29538408550976235325749 : Int) = (223970576050000000000 : Int) * 29538408550976235325749 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082F03AtanReduced - ((q11EdgeS000G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (29538408550976235325749) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29538408550976235325749 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082F03AtanReduced * ((q11EdgeS000G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082F03AtanReduced * ((q11EdgeS000G025082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (29538408550976235325749 : Int) = (223970576050000000000 : Int) * 29538408550976235325749 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F03AtanReduced - ((q11EdgeS000G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F03AtanReduced * ((q11EdgeS000G025082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (29538408550976235325749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082F03AtanRatio = N3.frac (223970576050000000000) (29538408550976235325749) := rfl
  have hInt35 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29538408550976235325749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 29538408550976235325749 = (223970576050000000000 : Int) * 29538408550976235325749 := rfl
  have hBridge38 : ((q11EdgeS000G025082F03AtanReduced - ((q11EdgeS000G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F03AtanReduced * ((q11EdgeS000G025082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082F03AtanDown_exact : rdn q11EdgeS000G025082F03AtanRatio = q11EdgeS000G025082F03AtanDown := by
  have hBridge1 : q11EdgeS000G025082F03AtanRatio = N3.frac (223970576050000000000) (29538408550976235325749) := rfl
  have hInt2 : 0 < (29538408550976235325749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8336882883 : Int) * 29538408550976235325749 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6969291137783232745633 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((8336882883 : Int)+1) * 29538408550976235325749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22569117413193002580115 rfl
  have hBridge5 : (rdn q11EdgeS000G025082F03AtanRatio) = N3.frac (8336882883) 1099511627776 := root129_rdn_cert (8336882883 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8336882883 : Int) * 1099511627776 = (8336882883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082F03AtanRatio) = q11EdgeS000G025082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082F03AtanUp_exact : rup q11EdgeS000G025082F03AtanRatio = q11EdgeS000G025082F03AtanUp := by
  have hBridge1 : q11EdgeS000G025082F03AtanRatio = N3.frac (223970576050000000000) (29538408550976235325749) := rfl
  have hInt2 : 0 < (29538408550976235325749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8336882884 : Int)-1) * 29538408550976235325749 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6969291137783232745632 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (8336882884 : Int) * 29538408550976235325749 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22569117413193002580116 rfl
  have hBridge5 : (rup q11EdgeS000G025082F03AtanRatio) = N3.frac (8336882884) 1099511627776 := root129_rup_cert (8336882884 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F03AtanUp = N3.frac (2084220721) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8336882884 : Int) * 274877906944 = (2084220721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082F03AtanRatio) = q11EdgeS000G025082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082F03AtanH0 : Rat := ((142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811 : Rat) / (55 * 2 ^ 400))
def q11EdgeS000G025082F03AtanH1 : Rat := ((117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863 : Rat) / (165 * 2 ^ 320))
def q11EdgeS000G025082F03AtanH2 : Rat := ((19434519622436911317042489453692448415037160790015137118154343807103389251 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G025082F03AtanH3 : Rat := ((16075799166327826180539884371547146973673007483191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G025082F03AtanH4 : Rat := ((13297558483215077196242735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G025082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F03AtanP1 : Rat := ((69503616204858391689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G025082F03AtanP2 : Rat := ((4830752665552254022626655493403744272721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G025082F03AtanP3 : Rat := ((335754779247140513235482846841901634573167459176269055815769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G025082F03AtanP4 : Rat := ((23336171315740207408426357155101377650524836699282364449422818850661009224743841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G025082F03AtanP5 : Rat := ((1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G025082F03AtanP6 : Rat := ((112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G025082F03AtanH6_exact : hsum (-q11EdgeS000G025082F03AtanDown ^ 2) 6 0 = q11EdgeS000G025082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge8 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (-69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082F03AtanH5_exact : hsum (-q11EdgeS000G025082F03AtanDown ^ 2) 5 1 = q11EdgeS000G025082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge8 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (-69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-69503616204858391689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH6)) = q11EdgeS000G025082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F03AtanDown ^ 2) 5 0 q11EdgeS000G025082F03AtanH6 q11EdgeS000G025082F03AtanH5 q11EdgeS000G025082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb67cf8ab8ed30c7 : q11EdgeS000G025082F03AtanH4 = N3.frac (13297558483215077196242735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanH4_exact : hsum (-q11EdgeS000G025082F03AtanDown ^ 2) 4 2 = q11EdgeS000G025082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge8 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (-69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F03AtanH4 = N3.frac (13297558483215077196242735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb67cf8ab8ed30c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69503616204858391689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-69503616204858391689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH5) = N3.frac (-69503616204858391689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-69503616204858391689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297558483215077196242735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH5)) = N3.frac (13297558483215077196242735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297558483215077196242735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297558483215077196242735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH5)) = q11EdgeS000G025082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F03AtanDown ^ 2) 4 1 q11EdgeS000G025082F03AtanH5 q11EdgeS000G025082F03AtanH4 q11EdgeS000G025082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_39d6148ceac75357 : q11EdgeS000G025082F03AtanH3 = N3.frac (16075799166327826180539884371547146973673007483191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanH3_exact : hsum (-q11EdgeS000G025082F03AtanDown ^ 2) 3 3 = q11EdgeS000G025082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge8 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (-69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F03AtanH3 = N3.frac (16075799166327826180539884371547146973673007483191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39d6148ceac75357
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F03AtanH4 = N3.frac (13297558483215077196242735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb67cf8ab8ed30c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69503616204858391689 : Int) * (13297558483215077196242735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-102692044586559957235541190280891791750069935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH4) = N3.frac (-102692044586559957235541190280891791750069935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-102692044586559957235541190280891791750069935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075799166327826180539884371547146973673007483191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH4)) = N3.frac (16075799166327826180539884371547146973673007483191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075799166327826180539884371547146973673007483191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075799166327826180539884371547146973673007483191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH4)) = q11EdgeS000G025082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F03AtanDown ^ 2) 3 2 q11EdgeS000G025082F03AtanH4 q11EdgeS000G025082F03AtanH3 q11EdgeS000G025082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_83ff452a04ba4a93 : q11EdgeS000G025082F03AtanH2 = N3.frac (19434519622436911317042489453692448415037160790015137118154343807103389251) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanH2_exact : hsum (-q11EdgeS000G025082F03AtanDown ^ 2) 2 4 = q11EdgeS000G025082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge8 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (-69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F03AtanH2 = N3.frac (19434519622436911317042489453692448415037160790015137118154343807103389251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83ff452a04ba4a93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F03AtanH3 = N3.frac (16075799166327826180539884371547146973673007483191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39d6148ceac75357
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69503616204858391689 : Int) * (16075799166327826180539884371547146973673007483191 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-159618025063261674756610895931051813032415123334284236664881423085657 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH3) = N3.frac (-159618025063261674756610895931051813032415123334284236664881423085657) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-159618025063261674756610895931051813032415123334284236664881423085657 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19434519622436911317042489453692448415037160790015137118154343807103389251 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH3)) = N3.frac (19434519622436911317042489453692448415037160790015137118154343807103389251) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19434519622436911317042489453692448415037160790015137118154343807103389251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19434519622436911317042489453692448415037160790015137118154343807103389251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH3)) = q11EdgeS000G025082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F03AtanDown ^ 2) 2 3 q11EdgeS000G025082F03AtanH3 q11EdgeS000G025082F03AtanH2 q11EdgeS000G025082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d423e85ad4c38c4 : q11EdgeS000G025082F03AtanH1 = N3.frac (117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanH1_exact : hsum (-q11EdgeS000G025082F03AtanDown ^ 2) 1 5 = q11EdgeS000G025082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge8 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (-69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F03AtanH1 = N3.frac (117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d423e85ad4c38c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F03AtanH2 = N3.frac (19434519622436911317042489453692448415037160790015137118154343807103389251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83ff452a04ba4a93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-69503616204858391689 : Int) * (19434519622436911317042489453692448415037160790015137118154343807103389251 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-1350769392963644501506512613951536882298730674028578647058939780690797275192389191700790334939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH2) = N3.frac (-1350769392963644501506512613951536882298730674028578647058939780690797275192389191700790334939) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-1350769392963644501506512613951536882298730674028578647058939780690797275192389191700790334939 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH2)) = N3.frac (117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH2)) = q11EdgeS000G025082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F03AtanDown ^ 2) 1 4 q11EdgeS000G025082F03AtanH2 q11EdgeS000G025082F03AtanH1 q11EdgeS000G025082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad47c7fe2d9f0ef8 : q11EdgeS000G025082F03AtanH0 = N3.frac (142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanH0_exact : hsum (-q11EdgeS000G025082F03AtanDown ^ 2) 0 6 = q11EdgeS000G025082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge8 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (-69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F03AtanH0 = N3.frac (142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad47c7fe2d9f0ef8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F03AtanH1 = N3.frac (117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d423e85ad4c38c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-69503616204858391689 : Int) * (117475234667471163598221674301483511692501852537593816611146111610880012526109653083687812410506863 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-2721651207967863694356658944348157534969951183379767341740011114068783516093627887292283742813975980901259399825553869 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH1) = N3.frac (-2721651207967863694356658944348157534969951183379767341740011114068783516093627887292283742813975980901259399825553869) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-2721651207967863694356658944348157534969951183379767341740011114068783516093627887292283742813975980901259399825553869 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH1)) = N3.frac (142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F03AtanDown ^ 2)) * q11EdgeS000G025082F03AtanH1)) = q11EdgeS000G025082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F03AtanDown ^ 2) 0 5 q11EdgeS000G025082F03AtanH1 q11EdgeS000G025082F03AtanH0 q11EdgeS000G025082F03AtanH1_exact hBridge33
theorem q11EdgeS000G025082F03AtanP0_exact : (q11EdgeS000G025082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_865c1b858bcce67c : q11EdgeS000G025082F03AtanP1 = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanP1_exact : (q11EdgeS000G025082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G025082F03AtanP1 = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_865c1b858bcce67c
  have hBridge2 : q11EdgeS000G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge10 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (69503616204858391689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F03AtanP0 * (q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69503616204858391689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (69503616204858391689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F03AtanP0 * (q11EdgeS000G025082F03AtanDown ^ 2)) = q11EdgeS000G025082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03AtanDown ^ 2) 0 q11EdgeS000G025082F03AtanP0 q11EdgeS000G025082F03AtanP1 q11EdgeS000G025082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ecbf054ec897f216 : q11EdgeS000G025082F03AtanP2 = N3.frac (4830752665552254022626655493403744272721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanP2_exact : (q11EdgeS000G025082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G025082F03AtanP2 = N3.frac (4830752665552254022626655493403744272721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ecbf054ec897f216
  have hBridge2 : q11EdgeS000G025082F03AtanP1 = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_865c1b858bcce67c
  have hBridge3 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge10 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69503616204858391689 : Int) * (69503616204858391689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4830752665552254022626655493403744272721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F03AtanP1 * (q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (4830752665552254022626655493403744272721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4830752665552254022626655493403744272721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4830752665552254022626655493403744272721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F03AtanP1 * (q11EdgeS000G025082F03AtanDown ^ 2)) = q11EdgeS000G025082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03AtanDown ^ 2) 1 q11EdgeS000G025082F03AtanP1 q11EdgeS000G025082F03AtanP2 q11EdgeS000G025082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bdf7e3c09d4127b5 : q11EdgeS000G025082F03AtanP3 = N3.frac (335754779247140513235482846841901634573167459176269055815769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanP3_exact : (q11EdgeS000G025082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G025082F03AtanP3 = N3.frac (335754779247140513235482846841901634573167459176269055815769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf7e3c09d4127b5
  have hBridge2 : q11EdgeS000G025082F03AtanP2 = N3.frac (4830752665552254022626655493403744272721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ecbf054ec897f216
  have hBridge3 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge10 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4830752665552254022626655493403744272721 : Int) * (69503616204858391689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (335754779247140513235482846841901634573167459176269055815769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F03AtanP2 * (q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (335754779247140513235482846841901634573167459176269055815769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (335754779247140513235482846841901634573167459176269055815769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (335754779247140513235482846841901634573167459176269055815769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F03AtanP2 * (q11EdgeS000G025082F03AtanDown ^ 2)) = q11EdgeS000G025082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03AtanDown ^ 2) 2 q11EdgeS000G025082F03AtanP2 q11EdgeS000G025082F03AtanP3 q11EdgeS000G025082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d7982be1ccfe6353 : q11EdgeS000G025082F03AtanP4 = N3.frac (23336171315740207408426357155101377650524836699282364449422818850661009224743841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanP4_exact : (q11EdgeS000G025082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G025082F03AtanP4 = N3.frac (23336171315740207408426357155101377650524836699282364449422818850661009224743841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7982be1ccfe6353
  have hBridge2 : q11EdgeS000G025082F03AtanP3 = N3.frac (335754779247140513235482846841901634573167459176269055815769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf7e3c09d4127b5
  have hBridge3 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge10 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (335754779247140513235482846841901634573167459176269055815769 : Int) * (69503616204858391689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23336171315740207408426357155101377650524836699282364449422818850661009224743841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F03AtanP3 * (q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (23336171315740207408426357155101377650524836699282364449422818850661009224743841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23336171315740207408426357155101377650524836699282364449422818850661009224743841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23336171315740207408426357155101377650524836699282364449422818850661009224743841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F03AtanP3 * (q11EdgeS000G025082F03AtanDown ^ 2)) = q11EdgeS000G025082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03AtanDown ^ 2) 3 q11EdgeS000G025082F03AtanP3 q11EdgeS000G025082F03AtanP4 q11EdgeS000G025082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d84901171ef55fc : q11EdgeS000G025082F03AtanP5 = N3.frac (1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanP5_exact : (q11EdgeS000G025082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G025082F03AtanP5 = N3.frac (1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d84901171ef55fc
  have hBridge2 : q11EdgeS000G025082F03AtanP4 = N3.frac (23336171315740207408426357155101377650524836699282364449422818850661009224743841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7982be1ccfe6353
  have hBridge3 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge10 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23336171315740207408426357155101377650524836699282364449422818850661009224743841 : Int) * (69503616204858391689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F03AtanP4 * (q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F03AtanP4 * (q11EdgeS000G025082F03AtanDown ^ 2)) = q11EdgeS000G025082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03AtanDown ^ 2) 4 q11EdgeS000G025082F03AtanP4 q11EdgeS000G025082F03AtanP5 q11EdgeS000G025082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e95e22e1b1a096e9 : q11EdgeS000G025082F03AtanP6 = N3.frac (112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanP6_exact : (q11EdgeS000G025082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G025082F03AtanP6 = N3.frac (112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e95e22e1b1a096e9
  have hBridge2 : q11EdgeS000G025082F03AtanP5 = N3.frac (1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d84901171ef55fc
  have hBridge3 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8336882883 : Int) * (8336882883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (69503616204858391689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F03AtanDown ^ 2) = (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanDown) := pow_two q11EdgeS000G025082F03AtanDown
  have hBridge10 : (q11EdgeS000G025082F03AtanDown ^ 2) = N3.frac (69503616204858391689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1621948294820032655397134592228524866484226195644356487229083544623812785412259447551672010268337449 : Int) * (69503616204858391689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F03AtanP5 * (q11EdgeS000G025082F03AtanDown ^ 2)) = N3.frac (112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F03AtanP5 * (q11EdgeS000G025082F03AtanDown ^ 2)) = q11EdgeS000G025082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F03AtanDown ^ 2) 5 q11EdgeS000G025082F03AtanP5 q11EdgeS000G025082F03AtanP6 q11EdgeS000G025082F03AtanP5_exact hBridge19
def q11EdgeS000G025082F03AtanSeries : QI := ⟨((18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Rat) / (715 * 2 ^ 520)), ((18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G025082F03AtanShifted : QI := ⟨((18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Rat) / (715 * 2 ^ 520)), ((18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G025082F03AtanPositive : QI := ⟨((73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239 : Rat) / (13637542724609375 * 2 ^ 520)), ((73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G025082F03AtanValue : QI := ⟨((1718772103057 : Rat) / 1099511627776), ((1718772103059 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0758ada215810352 : q11EdgeS000G025082F03AtanSeries.lo = N3.frac (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24fe6b0d66619685 : q11EdgeS000G025082F03AtanSeries.hi = N3.frac (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanSeries_exact : atser q11EdgeS000G025082F03AtanRatio = q11EdgeS000G025082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082F03AtanRatio q11EdgeS000G025082F03AtanDown q11EdgeS000G025082F03AtanUp q11EdgeS000G025082F03AtanH0 q11EdgeS000G025082F03AtanP6 q11EdgeS000G025082F03AtanSeries
    q11EdgeS000G025082F03AtanDown_exact q11EdgeS000G025082F03AtanUp_exact q11EdgeS000G025082F03AtanH0_exact q11EdgeS000G025082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F03AtanDown = N3.frac (8336882883) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082F03AtanUp = N3.frac (2084220721) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G025082F03AtanH0 = N3.frac (142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad47c7fe2d9f0ef8
  have hBridge7 : q11EdgeS000G025082F03AtanP6 = N3.frac (112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e95e22e1b1a096e9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8336882883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8336882883 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (8336882883 : Int) * (142021021643572004567381197801221304930598848654423913438344524598621550427410172076743202146664766752993773199101286581811 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (1184012624366467971855798128085039133570833044286574306170008142983020449153197197606684964363138349482221276789171667087177705041113 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanH0) = N3.frac (1184012624366467971855798128085039133570833044286574306170008142983020449153197197606684964363138349482221276789171667087177705041113) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8336882883 : Int) * (112731271787296057867730669681684934709573370056108264182865053720576071350233632085594302808669759760124687122069061361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (939827410142329321690861298123366190779214805053393737260969648261946114139149465385310733967917744143905690013708089204397583763 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanP6) = N3.frac (939827410142329321690861298123366190779214805053393737260969648261946114139149465385310733967917744143905690013708089204397583763) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (939827410142329321690861298123366190779214805053393737260969648261946114139149465385310733967917744143905690013708089204397583763 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (939827410142329321690861298123366190779214805053393737260969648261946114139149465385310733967917744143905690013708089204397583763 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanP6) / (13 : Rat)) = N3.frac (939827410142329321690861298123366190779214805053393737260969648261946114139149465385310733967917744143905690013708089204397583763) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1184012624366467971855798128085039133570833044286574306170008142983020449153197197606684964363138349482221276789171667087177705041113 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (939827410142329321690861298123366190779214805053393737260969648261946114139149465385310733967917744143905690013708089204397583763 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanH0) - ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanP6) / (13 : Rat))) = N3.frac (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1184012624366467971855798128085039133570833044286574306170008142983020449153197197606684964363138349482221276789171667087177705041113 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (939827410142329321690861298123366190779214805053393737260969648261946114139149465385310733967917744143905690013708089204397583763 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (18607984620501904565198241340540245810312939959688368812040909862907380947033166196835603182266199860552389950345665507367420998134842889537722295696942287509 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanH0) + ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanP6) / (13 : Rat))) = N3.frac (18607984620501904565198241340540245810312939959688368812040909862907380947033166196835603182266199860552389950345665507367420998134842889537722295696942287509) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2084220721 : Int) * 1099511627776 - (8336882883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G025082F03AtanUp - q11EdgeS000G025082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((18607984620501904565198241340540245810312939959688368812040909862907380947033166196835603182266199860552389950345665507367420998134842889537722295696942287509 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanH0) + ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F03AtanUp - q11EdgeS000G025082F03AtanDown)) = N3.frac (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082F03AtanSeries.lo = N3.frac (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0758ada215810352
  have hBridge52 : q11EdgeS000G025082F03AtanSeries.hi = N3.frac (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24fe6b0d66619685
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanH0) - ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanP6) / (13 : Rat))) = q11EdgeS000G025082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanH0) + ((q11EdgeS000G025082F03AtanDown * q11EdgeS000G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F03AtanUp - q11EdgeS000G025082F03AtanDown)) = q11EdgeS000G025082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_93a2534ab0827e15 : q11EdgeS000G025082F03AtanShifted.lo = N3.frac (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85aaa05c6f2eadd6 : q11EdgeS000G025082F03AtanShifted.hi = N3.frac (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanShifted_exact : atanS q11EdgeS000G025082F03AtanReduced = q11EdgeS000G025082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082F03AtanReduced q11EdgeS000G025082F03AtanRatio q11EdgeS000G025082F03AtanIndex q11EdgeS000G025082F03AtanSeries q11EdgeS000G025082F03AtanShifted
    q11EdgeS000G025082F03AtanIndex_exact q11EdgeS000G025082F03AtanRatio_exact q11EdgeS000G025082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F03AtanSeries.lo = N3.frac (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0758ada215810352
  have hBridge5 : q11EdgeS000G025082F03AtanSeries.hi = N3.frac (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24fe6b0d66619685
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082F03AtanSeries.lo) = N3.frac (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082F03AtanSeries.hi) = N3.frac (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082F03AtanShifted.lo = N3.frac (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93a2534ab0827e15
  have hBridge17 : q11EdgeS000G025082F03AtanShifted.hi = N3.frac (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85aaa05c6f2eadd6
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082F03AtanSeries.lo) = q11EdgeS000G025082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082F03AtanSeries.hi) = q11EdgeS000G025082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_76ad9385f5fa9227 : q11EdgeS000G025082F03AtanPositive.lo = N3.frac (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1193352497995cbb : q11EdgeS000G025082F03AtanPositive.hi = N3.frac (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F03AtanPositive_exact : atanP q11EdgeS000G025082F03AtanMagnitude = q11EdgeS000G025082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082F03AtanMagnitude q11EdgeS000G025082F03AtanReduced q11EdgeS000G025082F03AtanShifted q11EdgeS000G025082F03AtanPositive
    q11EdgeS000G025082F03AtanReduced_exact q11EdgeS000G025082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F03AtanMagnitude = N3.frac (29538408550976235325749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (29538408550976235325749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29314437974926235325748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082F03AtanShifted.lo = N3.frac (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93a2534ab0827e15
  have hBridge24 : q11EdgeS000G025082F03AtanShifted.hi = N3.frac (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85aaa05c6f2eadd6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (18607984622733954778674175785978087829615053868298616484046364235771678173165306990091735600652218724242786709724941763119226733505088192148413419690939763349 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F03AtanShifted.hi) = N3.frac (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (18607984620501904565198241237159230694656714573693626018470628877193752391159855098128941873452127305245948757961484770896469142305216988029832483213208073579 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F03AtanShifted.lo) = N3.frac (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082F03AtanPositive.lo = N3.frac (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76ad9385f5fa9227
  have hBridge46 : q11EdgeS000G025082F03AtanPositive.hi = N3.frac (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1193352497995cbb
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F03AtanShifted.hi) = q11EdgeS000G025082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F03AtanShifted.lo) = q11EdgeS000G025082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082F03AtanValue_exact : atanI q11EdgeS000G025082F03AtanArgument = q11EdgeS000G025082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082F03AtanArgument q11EdgeS000G025082F03AtanMagnitude q11EdgeS000G025082F03AtanPositive q11EdgeS000G025082F03AtanValue
    q11EdgeS000G025082F03AtanMagnitude_exact q11EdgeS000G025082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F03AtanArgument = N3.frac (29538408550976235325749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (29538408550976235325749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29538408550976235325749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F03AtanPositive.lo = N3.frac (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76ad9385f5fa9227
  have hBridge10 : q11EdgeS000G025082F03AtanPositive.hi = N3.frac (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1193352497995cbb
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1718772103057 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21194304198038629155946182227733674132571644953028838504172970864161846834878811398149383407524996399916759075564707830166238001719383394522864894274123189843059503964094464 rfl
  have hInt13 : (73173249045293202820241075075182615307540476066138865572351870904007274786859652461848618207450891226843467843271460376366053328162365825783454774711836627660782051670906239 : Int) * 1099511627776 < ((1718772103057 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25615181494876199585242430436900993744126336305386987985438095699612866453708034736681378912735433047340920507459401185265568766886777726139733050253953610156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G025082F03AtanPositive.lo) = N3.frac (1718772103057) 1099511627776 := root129_rdn_cert (1718772103057 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1718772103059 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21194304455376500371874041442783320579106275670590532768555677809593326761024642783578988464834261239968010103055480181971749388757637573196020578602683858188546876477800447 rfl
  have hInt17 : (73173249045335775799705544228897793263177234621989142153952915577117933131153209730473056534620755912134107974448328948777488927447723172086630443238051707742435190319327873 : Int) * 1099511627776 ≤ (1718772103059 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25615181237538328369314571221851347297591705587825293721055388754181386527562203351251773855426168207289669479968628833460057379848523547466577365925392941811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G025082F03AtanPositive.hi) = N3.frac (1718772103059) 1099511627776 := root129_rup_cert (1718772103059 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082F03AtanValue.lo = N3.frac (1718772103057) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G025082F03AtanValue.hi = N3.frac (1718772103059) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718772103057 : Int) * 1099511627776 = (1718772103057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082F03AtanPositive.lo) = q11EdgeS000G025082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718772103059 : Int) * 1099511627776 = (1718772103059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082F03AtanPositive.hi) = q11EdgeS000G025082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082F03 : EV := ⟨⟨((5114940408503 : Rat) / 1099511627776), ((2557470204255 : Rat) / 549755813888)⟩, ⟨((61019448521 : Rat) / 34359738368), ((1952622352673 : Rat) / 1099511627776)⟩, ⟨((1718772103057 : Rat) / 1099511627776), ((1718772103059 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G025082F03AtU_exact : edge q11EdgeS000G025082F03U q11EdgeS000G025082Y = q11EdgeS000G025082F03 := by
  refine q11Edge082_exact q11EdgeS000G025082F03U q11EdgeS000G025082Y q11EdgeS000G025082F03LogArgument q11EdgeS000G025082F03AtanArgument q11EdgeS000G025082F03LogValue q11EdgeS000G025082F03AtanValue q11EdgeS000G025082F03
    q11EdgeS000G025082F03LogArgument_exact q11EdgeS000G025082F03AtanArgument_exact q11EdgeS000G025082F03LogValue_exact q11EdgeS000G025082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F03U = N3.frac (29538408550976235325749) (5001913114507205005000) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (5001913114507205005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001913114507205004999 rfl
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (29538408550976235325749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29538408550976235325749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082F03LogValue.lo = N3.frac (61019448521) (17179869184) := rfl
  have hBridge25 : q11EdgeS000G025082F03LogValue.hi = N3.frac (1952622352673) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (61019448521 : Int) * (34359738368 : Int) = (61019448521 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.lo) = N3.frac (61019448521) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952622352673 : Int) * (1099511627776 : Int) = (1952622352673 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.hi) = N3.frac (1952622352673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082F03AtanValue.lo = N3.frac (1718772103057) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G025082F03AtanValue.hi = N3.frac (1718772103059) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((61019448521 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (26659710153 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.lo) - (1 : Rat)) = N3.frac (26659710153) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171864425953935589222740131840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29538408550976235325749 : Int) * (26659710153 : Int) * (171864425953935589222740131840000 : Int) = (787485410349923158975587877629597 : Int) * 5001913114507205005000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS000G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.lo) - (1 : Rat))) = N3.frac (787485410349923158975587877629597) (171864425953935589222740131840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (1718772103057 : Int) * (8593221297696779461137006592 : Int) = (601491215656791024976328125 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082F03AtanValue.lo) = N3.frac (601491215656791024976328125) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171864425953935589222740131840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171864425953935589222740131840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((787485410349923158975587877629597 : Int) * 8593221297696779461137006592 + (601491215656791024976328125 : Int) * 171864425953935589222740131840000) * (171864425953935589222740131840000 : Int) = (799515234663058979475114440129597 : Int) * 171864425953935589222740131840000 * 8593221297696779461137006592 := rfl
  have hBridge57 : ((q11EdgeS000G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F03AtanValue.lo)) = N3.frac (799515234663058979475114440129597) (171864425953935589222740131840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952622352673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853110724897 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.hi) - (1 : Rat)) = N3.frac (853110724897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29538408550976235325749 : Int) * (853110724897 : Int) * (5499661630525938855127684218880000 : Int) = (25199533131227079495769788319472853 : Int) * 5001913114507205005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.hi) - (1 : Rat))) = N3.frac (25199533131227079495769788319472853) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (1718772103059 : Int) * (8593221297696779461137006592 : Int) = (601491215657490933026484375 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082F03AtanValue.hi) = N3.frac (601491215657490933026484375) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25199533131227079495769788319472853 : Int) * 8593221297696779461137006592 + (601491215657490933026484375 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (25584487509247873692906738319472853 : Int) * 5499661630525938855127684218880000 * 8593221297696779461137006592 := rfl
  have hBridge77 : ((q11EdgeS000G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F03AtanValue.hi)) = N3.frac (25584487509247873692906738319472853) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171864425953935589222740131840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5114940408503 : Int) * 171864425953935589222740131840000 ≤ (799515234663058979475114440129597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133699218664037940074416829366272 rfl
  have hInt80 : (799515234663058979475114440129597 : Int) * 1099511627776 < ((5114940408503 : Int)+1) * 171864425953935589222740131840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38165207289897649148323302473727 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F03AtanValue.lo))) = N3.frac (5114940408503) 1099511627776 := root129_rdn_cert (5114940408503 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5114940408510 : Int)-1) * 5499661630525938855127684218880000 < (25584487509247873692906738319472853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4250745387183306729251549822844927 rfl
  have hInt84 : (25584487509247873692906738319472853 : Int) * 1099511627776 ≤ (5114940408510 : Int) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1248916243342632125876134396035072 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F03AtanValue.hi))) = N3.frac (5114940408510) 1099511627776 := root129_rup_cert (5114940408510 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082F03.g.lo = N3.frac (5114940408503) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5114940408503 : Int) * 1099511627776 = (5114940408503 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F03AtanValue.lo))) = q11EdgeS000G025082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082F03.g.hi = N3.frac (2557470204255) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5114940408510 : Int) * 549755813888 = (2557470204255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F03AtanValue.hi))) = q11EdgeS000G025082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082F03.l.lo = N3.frac (61019448521) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (61019448521 : Int) * 34359738368 = (61019448521 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.lo) = q11EdgeS000G025082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082F03.l.hi = N3.frac (1952622352673) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952622352673 : Int) * 1099511627776 = (1952622352673 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F03LogValue.hi) = q11EdgeS000G025082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082F03.a.lo = N3.frac (1718772103057) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718772103057 : Int) * 1099511627776 = (1718772103057 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G025082F03AtanValue.lo = q11EdgeS000G025082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082F03.a.hi = N3.frac (1718772103059) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718772103059 : Int) * 1099511627776 = (1718772103059 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G025082F03AtanValue.hi = q11EdgeS000G025082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082F03_exact : edge (q11EdgeS000G025082X + frequencyEdge 3) q11EdgeS000G025082Y = q11EdgeS000G025082F03 := by
  rw [q11EdgeS000G025082F03U_exact]
  exact q11EdgeS000G025082F03AtU_exact

end Li2Lean.P0.Q11Data
end
