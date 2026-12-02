/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G001.Coordinates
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
def q11EdgeS000G001082F01U : Rat := ((4883002233274531571701 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082F01LogArgument : Rat := ((23843721655766162243495957800526621304033401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082F01AtanArgument : Rat := ((4883002233274531571701 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082F01U_exact : q11EdgeS000G001082X + frequencyEdge 1 = q11EdgeS000G001082F01U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 2 + (3 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (4883002233274531571701 : Int) * 1250001654522545245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G001082X + frequencyEdge 1) = N3.frac (4883002233274531571701) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082F01U = N3.frac (4883002233274531571701) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4883002233274531571701 : Int) * 1250001654522545245000 = (4883002233274531571701 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X + frequencyEdge 1) = q11EdgeS000G001082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082F01LogArgument_exact : q11EdgeS000G001082F01U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082F01LogArgument := by
  have hBridge1 : q11EdgeS000G001082F01U = N3.frac (4883002233274531571701) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4883002233274531571701 : Int) * (4883002233274531571701 : Int) * (1562504136309100557352723993072110025000000 : Int) = (23843710810164062844365332800526621304033401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082F01U * q11EdgeS000G001082F01U) = N3.frac (23843710810164062844365332800526621304033401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01U ^ 2) = (q11EdgeS000G001082F01U * q11EdgeS000G001082F01U) := pow_two q11EdgeS000G001082F01U
  have hBridge8 : (q11EdgeS000G001082F01U ^ 2) = N3.frac (23843710810164062844365332800526621304033401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt10 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658653235000000 : Int) * (658653235000000 : Int) * (62500165452364022294108959722884401 : Int) = (433824083975965225000000000000 : Int) * 250000330904509049 * 250000330904509049 := rfl
  have hBridge14 : (q11EdgeS000G001082Y * q11EdgeS000G001082Y) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G001082Y ^ 2) = (q11EdgeS000G001082Y * q11EdgeS000G001082Y) := pow_two q11EdgeS000G001082Y
  have hBridge16 : (q11EdgeS000G001082Y ^ 2) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := hBridge15.trans hBridge14
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23843710810164062844365332800526621304033401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (23843721655766162243495957800526621304033401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082F01U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (23843721655766162243495957800526621304033401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082F01LogArgument = N3.frac (23843721655766162243495957800526621304033401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23843721655766162243495957800526621304033401 : Int) * 1562504136309100557352723993072110025000000 = (23843721655766162243495957800526621304033401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082F01U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082F01AtanArgument_exact : q11EdgeS000G001082F01U / q11EdgeS000G001082Y = q11EdgeS000G001082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G001082F01U = N3.frac (4883002233274531571701) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4883002233274531571701 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (4883002233274531571701 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082F01U / q11EdgeS000G001082Y) = N3.frac (4883002233274531571701) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082F01AtanArgument = N3.frac (4883002233274531571701) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4883002233274531571701 : Int) * 3293266175000000000 = (4883002233274531571701 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082F01U / q11EdgeS000G001082Y) = q11EdgeS000G001082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082F01LogK : Int := 4
def q11EdgeS000G001082F01LogDown : Rat := ((1048655192359 : Rat) / 1099511627776)
def q11EdgeS000G001082F01LogUp : Rat := ((131081899045 : Rat) / 137438953472)
def q11EdgeS000G001082F01LogY : Rat := ((-50856435417 : Rat) / 2148166820135)
theorem q11EdgeS000G001082F01LogK_exact : logRed q11EdgeS000G001082F01LogArgument = q11EdgeS000G001082F01LogK := by
  have hBridge1 : q11EdgeS000G001082F01LogArgument = N3.frac (23843721655766162243495957800526621304033401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-274189679886801939533792690715407067473399 : Int) * 23843721655766162243495957800526621304033401 + (4184118464830238238252288077307999553322519 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082F01LogArgument.num = (23843721655766162243495957800526621304033401 : Int) ∧ q11EdgeS000G001082F01LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (-274189679886801939533792690715407067473399) (4184118464830238238252288077307999553322519) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23843721655766162243495957800526621304033401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23843721655766162243495957800526621304033401 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23843721655766162243495957800526621304033401 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25000066180945608917643583889153760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23843721655766162243495957800526621304033401 : Int) * 1 * (25000066180945608917643583889153760400000000 : Int) = (23843721655766162243495957800526621304033401 : Int) * 1562504136309100557352723993072110025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082F01LogArgument / pow2z (4 : Int)) = N3.frac (23843721655766162243495957800526621304033401) (25000066180945608917643583889153760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25000066180945608917643583889153760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000066180945608917643583889153760399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23843721655766162243495957800526621304033401 : Int) * 3 ≤ (4 : Int) * 25000066180945608917643583889153760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28469099756483948940086462155035177687899797 rfl
  have hBridge42 : (q11EdgeS000G001082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25000066180945608917643583889153760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000066180945608917643583889153760399999999 rfl
  have hInt45 : (2 : Int) * 25000066180945608917643583889153760400000000 ≤ (23843721655766162243495957800526621304033401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21531032605407268895200705623272343112100203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G001082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23843721655766162243495957800526621304033401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G001082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G001082F01LogDown_exact : rdn (q11EdgeS000G001082F01LogArgument / pow2z q11EdgeS000G001082F01LogK) = q11EdgeS000G001082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogArgument = N3.frac (23843721655766162243495957800526621304033401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25000066180945608917643583889153760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23843721655766162243495957800526621304033401 : Int) * 1 * (25000066180945608917643583889153760400000000 : Int) = (23843721655766162243495957800526621304033401 : Int) * 1562504136309100557352723993072110025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F01LogArgument / pow2z q11EdgeS000G001082F01LogK) = N3.frac (23843721655766162243495957800526621304033401) (25000066180945608917643583889153760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000066180945608917643583889153760400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048655192359 : Int) * 25000066180945608917643583889153760400000000 ≤ (23843721655766162243495957800526621304033401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2066964718834377850540154029087744183346176 rfl
  have hInt18 : (23843721655766162243495957800526621304033401 : Int) * 1099511627776 < ((1048655192359 : Int)+1) * 25000066180945608917643583889153760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22933101462111231067103429860066016216653823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082F01LogArgument / pow2z q11EdgeS000G001082F01LogK)) = N3.frac (1048655192359) 1099511627776 := root129_rdn_cert (1048655192359 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F01LogDown = N3.frac (1048655192359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048655192359 : Int) * 1099511627776 = (1048655192359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082F01LogArgument / pow2z q11EdgeS000G001082F01LogK)) = q11EdgeS000G001082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F01LogUp_exact : rup (q11EdgeS000G001082F01LogArgument / pow2z q11EdgeS000G001082F01LogK) = q11EdgeS000G001082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogArgument = N3.frac (23843721655766162243495957800526621304033401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25000066180945608917643583889153760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23843721655766162243495957800526621304033401 : Int) * 1 * (25000066180945608917643583889153760400000000 : Int) = (23843721655766162243495957800526621304033401 : Int) * 1562504136309100557352723993072110025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F01LogArgument / pow2z q11EdgeS000G001082F01LogK) = N3.frac (23843721655766162243495957800526621304033401) (25000066180945608917643583889153760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000066180945608917643583889153760400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048655192360 : Int)-1) * 25000066180945608917643583889153760400000000 < (23843721655766162243495957800526621304033401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2066964718834377850540154029087744183346175 rfl
  have hInt18 : (23843721655766162243495957800526621304033401 : Int) * 1099511627776 ≤ (1048655192360 : Int) * 25000066180945608917643583889153760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22933101462111231067103429860066016216653824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082F01LogArgument / pow2z q11EdgeS000G001082F01LogK)) = N3.frac (1048655192360) 1099511627776 := root129_rup_cert (1048655192360 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F01LogUp = N3.frac (131081899045) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048655192360 : Int) * 137438953472 = (131081899045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082F01LogArgument / pow2z q11EdgeS000G001082F01LogK)) = q11EdgeS000G001082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F01LogY_exact : logCoordinate q11EdgeS000G001082F01LogDown = q11EdgeS000G001082F01LogY := by
  have hBridge1 : q11EdgeS000G001082F01LogDown = N3.frac (1048655192359) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048655192359 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50856435417 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082F01LogDown - (1 : Rat)) = N3.frac (-50856435417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048655192359 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148166820135 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082F01LogDown + (1 : Rat)) = N3.frac (2148166820135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50856435417 : Int) * 1099511627776 * (2148166820135 : Int) = (-50856435417 : Int) * 1099511627776 * (2148166820135 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082F01LogDown - (1 : Rat)) / (q11EdgeS000G001082F01LogDown + (1 : Rat))) = N3.frac (-50856435417) (2148166820135) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082F01LogDown = ((q11EdgeS000G001082F01LogDown - (1 : Rat)) / (q11EdgeS000G001082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082F01LogDown = N3.frac (-50856435417) (2148166820135) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt23 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50856435417 : Int) * 2148166820135 = (-50856435417 : Int) * 2148166820135 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082F01LogDown = q11EdgeS000G001082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082F01LogH0 : Rat := ((23022574403618995267359377698592859615052933167870925593737579362749889243115366309254010776069320079679053526830912920646724 : Rat) / 23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875)
def q11EdgeS000G001082F01LogH1 : Rat := ((4989796112397065834351632066856887891485535652614157701714759675948203780552585345114533330416170923 : Rat) / 14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625)
def q11EdgeS000G001082F01LogH2 : Rat := ((216274149484191868994818017455437385186152367799772040135991001598112922144 : Rat) / 1080937817237505888274979649800297136486513428302621884608891695146771546875)
def q11EdgeS000G001082F01LogH3 : Rat := ((33477731943128835385286841979428631957099613839921 : Rat) / 234241964946859783685023154257772686221692983656875)
def q11EdgeS000G001082F01LogH4 : Rat := ((50784104951628003283275476 : Rat) / 456847448025762826700404275)
def q11EdgeS000G001082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F01LogP1 : Rat := ((2586377023323491963889 : Rat) / 4614620687128917441418225)
def q11EdgeS000G001082F01LogP2 : Rat := ((6689346106775686894159957695594762080004321 : Rat) / 21294724086078162153183923114342971474699362150625)
def q11EdgeS000G001082F01LogP3 : Rat := ((17301171071623090907311650713527084562727972004278687337895964369 : Rat) / 98267074294318717115907240890936103316955766209329262237171972286070140625)
def q11EdgeS000G001082F01LogP4 : Rat := ((44747351336235039446449984462074631559906913714443101094273483486211256333895378671041 : Rat) / 453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625)
def q11EdgeS000G001082F01LogP5 : Rat := ((115733521350622061914386620009244330900583947452479606982609161083840624810561913044054524254699375982038449 : Rat) / 2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625)
def q11EdgeS000G001082F01LogP6 : Rat := ((299330520449567691801755189691037063723894450911602309054201301382078283592335415118716100131796710038730590369889742856517568161 : Rat) / 9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625)
theorem q11EdgeS000G001082F01LogH6_exact : hsum (q11EdgeS000G001082F01LogY ^ 2) 6 0 = q11EdgeS000G001082F01LogH6 := by
  have hBridge1 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt2 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge6 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge8 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082F01LogH5_exact : hsum (q11EdgeS000G001082F01LogY ^ 2) 5 1 = q11EdgeS000G001082F01LogH5 := by
  have hBridge1 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt2 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge6 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge8 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586377023323491963889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4614620687128917441418225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH6)) = q11EdgeS000G001082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 5 0 q11EdgeS000G001082F01LogH6 q11EdgeS000G001082F01LogH5 q11EdgeS000G001082F01LogH6_exact hBridge32
theorem q11EdgeS000G001082F01LogH4_exact : hsum (q11EdgeS000G001082F01LogY ^ 2) 4 2 = q11EdgeS000G001082F01LogH4 := by
  have hBridge1 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt2 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge6 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge8 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogH4 = N3.frac (50784104951628003283275476) (456847448025762826700404275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50760827558418091855600475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586377023323491963889 : Int) * (1 : Int) * (50760827558418091855600475 : Int) = (2586377023323491963889 : Int) * 4614620687128917441418225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH5) = N3.frac (2586377023323491963889) (50760827558418091855600475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50760827558418091855600475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456847448025762826700404275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50760827558418091855600475 + (2586377023323491963889 : Int) * 9) * (456847448025762826700404275 : Int) = (50784104951628003283275476 : Int) * 9 * 50760827558418091855600475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH5)) = N3.frac (50784104951628003283275476) (456847448025762826700404275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456847448025762826700404275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456847448025762826700404275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50784104951628003283275476 : Int) * 456847448025762826700404275 = (50784104951628003283275476 : Int) * 456847448025762826700404275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH5)) = q11EdgeS000G001082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 4 1 q11EdgeS000G001082F01LogH5 q11EdgeS000G001082F01LogH4 q11EdgeS000G001082F01LogH5_exact hBridge32
theorem q11EdgeS000G001082F01LogH3_exact : hsum (q11EdgeS000G001082F01LogY ^ 2) 3 3 = q11EdgeS000G001082F01LogH3 := by
  have hBridge1 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt2 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge6 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge8 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogH3 = N3.frac (33477731943128835385286841979428631957099613839921) (234241964946859783685023154257772686221692983656875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F01LogH4 = N3.frac (50784104951628003283275476) (456847448025762826700404275) := rfl
  have hInt19 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456847448025762826700404275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234241964946859783685023154257772686221692983656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586377023323491963889 : Int) * (50784104951628003283275476 : Int) * (234241964946859783685023154257772686221692983656875 : Int) = (14594093577437715997819942603962496857759031796 : Int) * 4614620687128917441418225 * 456847448025762826700404275 := rfl
  have hBridge23 : ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH4) = N3.frac (14594093577437715997819942603962496857759031796) (234241964946859783685023154257772686221692983656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234241964946859783685023154257772686221692983656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (234241964946859783685023154257772686221692983656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234241964946859783685023154257772686221692983656875 + (14594093577437715997819942603962496857759031796 : Int) * 7) * (234241964946859783685023154257772686221692983656875 : Int) = (33477731943128835385286841979428631957099613839921 : Int) * 7 * 234241964946859783685023154257772686221692983656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH4)) = N3.frac (33477731943128835385286841979428631957099613839921) (234241964946859783685023154257772686221692983656875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (234241964946859783685023154257772686221692983656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (234241964946859783685023154257772686221692983656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33477731943128835385286841979428631957099613839921 : Int) * 234241964946859783685023154257772686221692983656875 = (33477731943128835385286841979428631957099613839921 : Int) * 234241964946859783685023154257772686221692983656875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH4)) = q11EdgeS000G001082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 3 2 q11EdgeS000G001082F01LogH4 q11EdgeS000G001082F01LogH3 q11EdgeS000G001082F01LogH4_exact hBridge32
theorem q11EdgeS000G001082F01LogH2_exact : hsum (q11EdgeS000G001082F01LogY ^ 2) 2 4 = q11EdgeS000G001082F01LogH2 := by
  have hBridge1 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt2 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge6 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge8 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogH2 = N3.frac (216274149484191868994818017455437385186152367799772040135991001598112922144) (1080937817237505888274979649800297136486513428302621884608891695146771546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F01LogH3 = N3.frac (33477731943128835385286841979428631957099613839921) (234241964946859783685023154257772686221692983656875) := rfl
  have hInt19 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (234241964946859783685023154257772686221692983656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1080937817237505888274979649800297136486513428302621884608891695146771546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586377023323491963889 : Int) * (33477731943128835385286841979428631957099613839921 : Int) * (1080937817237505888274979649800297136486513428302621884608891695146771546875 : Int) = (86586036690691339822087495377957888849682139247663214212662568758612769 : Int) * 4614620687128917441418225 * 234241964946859783685023154257772686221692983656875 := rfl
  have hBridge23 : ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH3) = N3.frac (86586036690691339822087495377957888849682139247663214212662568758612769) (1080937817237505888274979649800297136486513428302621884608891695146771546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1080937817237505888274979649800297136486513428302621884608891695146771546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1080937817237505888274979649800297136486513428302621884608891695146771546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1080937817237505888274979649800297136486513428302621884608891695146771546875 + (86586036690691339822087495377957888849682139247663214212662568758612769 : Int) * 5) * (1080937817237505888274979649800297136486513428302621884608891695146771546875 : Int) = (216274149484191868994818017455437385186152367799772040135991001598112922144 : Int) * 5 * 1080937817237505888274979649800297136486513428302621884608891695146771546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH3)) = N3.frac (216274149484191868994818017455437385186152367799772040135991001598112922144) (1080937817237505888274979649800297136486513428302621884608891695146771546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1080937817237505888274979649800297136486513428302621884608891695146771546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1080937817237505888274979649800297136486513428302621884608891695146771546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216274149484191868994818017455437385186152367799772040135991001598112922144 : Int) * 1080937817237505888274979649800297136486513428302621884608891695146771546875 = (216274149484191868994818017455437385186152367799772040135991001598112922144 : Int) * 1080937817237505888274979649800297136486513428302621884608891695146771546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH3)) = q11EdgeS000G001082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 2 3 q11EdgeS000G001082F01LogH3 q11EdgeS000G001082F01LogH2 q11EdgeS000G001082F01LogH3_exact hBridge32
theorem q11EdgeS000G001082F01LogH1_exact : hsum (q11EdgeS000G001082F01LogY ^ 2) 1 5 = q11EdgeS000G001082F01LogH1 := by
  have hBridge1 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt2 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge6 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge8 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogH1 = N3.frac (4989796112397065834351632066856887891485535652614157701714759675948203780552585345114533330416170923) (14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F01LogH2 = N3.frac (216274149484191868994818017455437385186152367799772040135991001598112922144) (1080937817237505888274979649800297136486513428302621884608891695146771546875) := rfl
  have hInt19 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1080937817237505888274979649800297136486513428302621884608891695146771546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4988118012924171602048492003425464765680661194661768557151101586073029122347392839562495077066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586377023323491963889 : Int) * (216274149484191868994818017455437385186152367799772040135991001598112922144 : Int) * (4988118012924171602048492003425464765680661194661768557151101586073029122347392839562495077066796875 : Int) = (559366490964744101046687810474375268291485984129714854552696625058219401730835184012751116458016 : Int) * 4614620687128917441418225 * 1080937817237505888274979649800297136486513428302621884608891695146771546875 := rfl
  have hBridge23 : ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH2) = N3.frac (559366490964744101046687810474375268291485984129714854552696625058219401730835184012751116458016) (4988118012924171602048492003425464765680661194661768557151101586073029122347392839562495077066796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4988118012924171602048492003425464765680661194661768557151101586073029122347392839562495077066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4988118012924171602048492003425464765680661194661768557151101586073029122347392839562495077066796875 + (559366490964744101046687810474375268291485984129714854552696625058219401730835184012751116458016 : Int) * 3) * (14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625 : Int) = (4989796112397065834351632066856887891485535652614157701714759675948203780552585345114533330416170923 : Int) * 3 * 4988118012924171602048492003425464765680661194661768557151101586073029122347392839562495077066796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH2)) = N3.frac (4989796112397065834351632066856887891485535652614157701714759675948203780552585345114533330416170923) (14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4989796112397065834351632066856887891485535652614157701714759675948203780552585345114533330416170923 : Int) * 14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625 = (4989796112397065834351632066856887891485535652614157701714759675948203780552585345114533330416170923 : Int) * 14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH2)) = q11EdgeS000G001082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 1 4 q11EdgeS000G001082F01LogH2 q11EdgeS000G001082F01LogH1 q11EdgeS000G001082F01LogH2_exact hBridge32
theorem q11EdgeS000G001082F01LogH0_exact : hsum (q11EdgeS000G001082F01LogY ^ 2) 0 6 = q11EdgeS000G001082F01LogH0 := by
  have hBridge1 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt2 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge6 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge8 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F01LogH0 = N3.frac (23022574403618995267359377698592859615052933167870925593737579362749889243115366309254010776069320079679053526830912920646724) (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F01LogH1 = N3.frac (4989796112397065834351632066856887891485535652614157701714759675948203780552585345114533330416170923) (14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625) := rfl
  have hInt19 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586377023323491963889 : Int) * (4989796112397065834351632066856887891485535652614157701714759675948203780552585345114533330416170923 : Int) * (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 : Int) = (4301831338724218490130136495461429496041663186763975871371607759177540755537696886354561509361144240526659032854922599849 : Int) * 4614620687128917441418225 * 14964354038772514806145476010276394297041983583985305671453304758219087367042178518687485231200390625 := rfl
  have hBridge23 : ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH1) = N3.frac (4301831338724218490130136495461429496041663186763975871371607759177540755537696886354561509361144240526659032854922599849) (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 + (4301831338724218490130136495461429496041663186763975871371607759177540755537696886354561509361144240526659032854922599849 : Int) * 1) * (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 : Int) = (23022574403618995267359377698592859615052933167870925593737579362749889243115366309254010776069320079679053526830912920646724 : Int) * 1 * 23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH1)) = N3.frac (23022574403618995267359377698592859615052933167870925593737579362749889243115366309254010776069320079679053526830912920646724) (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23022574403618995267359377698592859615052933167870925593737579362749889243115366309254010776069320079679053526830912920646724 : Int) * 23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 = (23022574403618995267359377698592859615052933167870925593737579362749889243115366309254010776069320079679053526830912920646724 : Int) * 23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F01LogY ^ 2) * q11EdgeS000G001082F01LogH1)) = q11EdgeS000G001082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 0 5 q11EdgeS000G001082F01LogH1 q11EdgeS000G001082F01LogH0 q11EdgeS000G001082F01LogH1_exact hBridge32
theorem q11EdgeS000G001082F01LogP0_exact : (q11EdgeS000G001082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F01LogP0 := by
  have hBridge1 : q11EdgeS000G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082F01LogP1_exact : (q11EdgeS000G001082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F01LogP1 := by
  have hBridge1 : q11EdgeS000G001082F01LogP1 = N3.frac (2586377023323491963889) (4614620687128917441418225) := rfl
  have hBridge2 : q11EdgeS000G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt4 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge8 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge10 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2586377023323491963889 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 1 * 4614620687128917441418225 := rfl
  have hBridge15 : (q11EdgeS000G001082F01LogP0 * (q11EdgeS000G001082F01LogY ^ 2)) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2586377023323491963889 : Int) * 4614620687128917441418225 = (2586377023323491963889 : Int) * 4614620687128917441418225 := rfl
  have hBridge19 : (q11EdgeS000G001082F01LogP0 * (q11EdgeS000G001082F01LogY ^ 2)) = q11EdgeS000G001082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 0 q11EdgeS000G001082F01LogP0 q11EdgeS000G001082F01LogP1 q11EdgeS000G001082F01LogP0_exact hBridge19
theorem q11EdgeS000G001082F01LogP2_exact : (q11EdgeS000G001082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F01LogP2 := by
  have hBridge1 : q11EdgeS000G001082F01LogP2 = N3.frac (6689346106775686894159957695594762080004321) (21294724086078162153183923114342971474699362150625) := rfl
  have hBridge2 : q11EdgeS000G001082F01LogP1 = N3.frac (2586377023323491963889) (4614620687128917441418225) := rfl
  have hBridge3 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt4 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge8 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge10 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge9.trans hBridge8
  have hInt11 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21294724086078162153183923114342971474699362150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2586377023323491963889 : Int) * (2586377023323491963889 : Int) * (21294724086078162153183923114342971474699362150625 : Int) = (6689346106775686894159957695594762080004321 : Int) * 4614620687128917441418225 * 4614620687128917441418225 := rfl
  have hBridge15 : (q11EdgeS000G001082F01LogP1 * (q11EdgeS000G001082F01LogY ^ 2)) = N3.frac (6689346106775686894159957695594762080004321) (21294724086078162153183923114342971474699362150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21294724086078162153183923114342971474699362150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21294724086078162153183923114342971474699362150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6689346106775686894159957695594762080004321 : Int) * 21294724086078162153183923114342971474699362150625 = (6689346106775686894159957695594762080004321 : Int) * 21294724086078162153183923114342971474699362150625 := rfl
  have hBridge19 : (q11EdgeS000G001082F01LogP1 * (q11EdgeS000G001082F01LogY ^ 2)) = q11EdgeS000G001082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 1 q11EdgeS000G001082F01LogP1 q11EdgeS000G001082F01LogP2 q11EdgeS000G001082F01LogP1_exact hBridge19
theorem q11EdgeS000G001082F01LogP3_exact : (q11EdgeS000G001082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F01LogP3 := by
  have hBridge1 : q11EdgeS000G001082F01LogP3 = N3.frac (17301171071623090907311650713527084562727972004278687337895964369) (98267074294318717115907240890936103316955766209329262237171972286070140625) := rfl
  have hBridge2 : q11EdgeS000G001082F01LogP2 = N3.frac (6689346106775686894159957695594762080004321) (21294724086078162153183923114342971474699362150625) := rfl
  have hBridge3 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt4 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge8 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge10 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge9.trans hBridge8
  have hInt11 : (21294724086078162153183923114342971474699362150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98267074294318717115907240890936103316955766209329262237171972286070140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6689346106775686894159957695594762080004321 : Int) * (2586377023323491963889 : Int) * (98267074294318717115907240890936103316955766209329262237171972286070140625 : Int) = (17301171071623090907311650713527084562727972004278687337895964369 : Int) * 21294724086078162153183923114342971474699362150625 * 4614620687128917441418225 := rfl
  have hBridge15 : (q11EdgeS000G001082F01LogP2 * (q11EdgeS000G001082F01LogY ^ 2)) = N3.frac (17301171071623090907311650713527084562727972004278687337895964369) (98267074294318717115907240890936103316955766209329262237171972286070140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98267074294318717115907240890936103316955766209329262237171972286070140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98267074294318717115907240890936103316955766209329262237171972286070140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17301171071623090907311650713527084562727972004278687337895964369 : Int) * 98267074294318717115907240890936103316955766209329262237171972286070140625 = (17301171071623090907311650713527084562727972004278687337895964369 : Int) * 98267074294318717115907240890936103316955766209329262237171972286070140625 := rfl
  have hBridge19 : (q11EdgeS000G001082F01LogP2 * (q11EdgeS000G001082F01LogY ^ 2)) = q11EdgeS000G001082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 2 q11EdgeS000G001082F01LogP2 q11EdgeS000G001082F01LogP3 q11EdgeS000G001082F01LogP2_exact hBridge19
theorem q11EdgeS000G001082F01LogP4_exact : (q11EdgeS000G001082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F01LogP4 := by
  have hBridge1 : q11EdgeS000G001082F01LogP4 = N3.frac (44747351336235039446449984462074631559906913714443101094273483486211256333895378671041) (453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625) := rfl
  have hBridge2 : q11EdgeS000G001082F01LogP3 = N3.frac (17301171071623090907311650713527084562727972004278687337895964369) (98267074294318717115907240890936103316955766209329262237171972286070140625) := rfl
  have hBridge3 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt4 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge8 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge10 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge9.trans hBridge8
  have hInt11 : (98267074294318717115907240890936103316955766209329262237171972286070140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17301171071623090907311650713527084562727972004278687337895964369 : Int) * (2586377023323491963889 : Int) * (453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625 : Int) = (44747351336235039446449984462074631559906913714443101094273483486211256333895378671041 : Int) * 98267074294318717115907240890936103316955766209329262237171972286070140625 * 4614620687128917441418225 := rfl
  have hBridge15 : (q11EdgeS000G001082F01LogP3 * (q11EdgeS000G001082F01LogY ^ 2)) = N3.frac (44747351336235039446449984462074631559906913714443101094273483486211256333895378671041) (453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44747351336235039446449984462074631559906913714443101094273483486211256333895378671041 : Int) * 453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625 = (44747351336235039446449984462074631559906913714443101094273483486211256333895378671041 : Int) * 453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625 := rfl
  have hBridge19 : (q11EdgeS000G001082F01LogP3 * (q11EdgeS000G001082F01LogY ^ 2)) = q11EdgeS000G001082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 3 q11EdgeS000G001082F01LogP3 q11EdgeS000G001082F01LogP4 q11EdgeS000G001082F01LogP3_exact hBridge19
theorem q11EdgeS000G001082F01LogP5_exact : (q11EdgeS000G001082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F01LogP5 := by
  have hBridge1 : q11EdgeS000G001082F01LogP5 = N3.frac (115733521350622061914386620009244330900583947452479606982609161083840624810561913044054524254699375982038449) (2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625) := rfl
  have hBridge2 : q11EdgeS000G001082F01LogP4 = N3.frac (44747351336235039446449984462074631559906913714443101094273483486211256333895378671041) (453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625) := rfl
  have hBridge3 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt4 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge8 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge10 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge9.trans hBridge8
  have hInt11 : (453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44747351336235039446449984462074631559906913714443101094273483486211256333895378671041 : Int) * (2586377023323491963889 : Int) * (2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625 : Int) = (115733521350622061914386620009244330900583947452479606982609161083840624810561913044054524254699375982038449 : Int) * 453465273902197418368044727584133160516423744969251687013736507824820829304308439960226825187890625 * 4614620687128917441418225 := rfl
  have hBridge15 : (q11EdgeS000G001082F01LogP4 * (q11EdgeS000G001082F01LogY ^ 2)) = N3.frac (115733521350622061914386620009244330900583947452479606982609161083840624810561913044054524254699375982038449) (2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115733521350622061914386620009244330900583947452479606982609161083840624810561913044054524254699375982038449 : Int) * 2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625 = (115733521350622061914386620009244330900583947452479606982609161083840624810561913044054524254699375982038449 : Int) * 2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625 := rfl
  have hBridge19 : (q11EdgeS000G001082F01LogP4 * (q11EdgeS000G001082F01LogY ^ 2)) = q11EdgeS000G001082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 4 q11EdgeS000G001082F01LogP4 q11EdgeS000G001082F01LogP5 q11EdgeS000G001082F01LogP4_exact hBridge19
theorem q11EdgeS000G001082F01LogP6_exact : (q11EdgeS000G001082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F01LogP6 := by
  have hBridge1 : q11EdgeS000G001082F01LogP6 = N3.frac (299330520449567691801755189691037063723894450911602309054201301382078283592335415118716100131796710038730590369889742856517568161) (9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625) := rfl
  have hBridge2 : q11EdgeS000G001082F01LogP5 = N3.frac (115733521350622061914386620009244330900583947452479606982609161083840624810561913044054524254699375982038449) (2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625) := rfl
  have hBridge3 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hInt4 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge8 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge10 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge9.trans hBridge8
  have hInt11 : (2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115733521350622061914386620009244330900583947452479606982609161083840624810561913044054524254699375982038449 : Int) * (2586377023323491963889 : Int) * (9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625 : Int) = (299330520449567691801755189691037063723894450911602309054201301382078283592335415118716100131796710038730590369889742856517568161 : Int) * 2092570233843661004442658869281581653232444682244014692533291614090064700214529873851605110414541721403502442527096181640625 * 4614620687128917441418225 := rfl
  have hBridge15 : (q11EdgeS000G001082F01LogP5 * (q11EdgeS000G001082F01LogY ^ 2)) = N3.frac (299330520449567691801755189691037063723894450911602309054201301382078283592335415118716100131796710038730590369889742856517568161) (9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299330520449567691801755189691037063723894450911602309054201301382078283592335415118716100131796710038730590369889742856517568161 : Int) * 9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625 = (299330520449567691801755189691037063723894450911602309054201301382078283592335415118716100131796710038730590369889742856517568161 : Int) * 9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625 := rfl
  have hBridge19 : (q11EdgeS000G001082F01LogP5 * (q11EdgeS000G001082F01LogY ^ 2)) = q11EdgeS000G001082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01LogY ^ 2) 5 q11EdgeS000G001082F01LogP5 q11EdgeS000G001082F01LogP6 q11EdgeS000G001082F01LogP5_exact hBridge19
def q11EdgeS000G001082F01LogPositive : QI := ⟨((1498211690821 : Rat) / 549755813888), ((749105845411 : Rat) / 274877906944)⟩
theorem q11EdgeS000G001082F01LogPositive_exact : logPos q11EdgeS000G001082F01LogArgument q11EdgeS000G001082F01LogK = q11EdgeS000G001082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082F01LogArgument q11EdgeS000G001082F01LogK q11EdgeS000G001082F01LogDown q11EdgeS000G001082F01LogUp q11EdgeS000G001082F01LogY q11EdgeS000G001082F01LogH0 q11EdgeS000G001082F01LogP6 q11EdgeS000G001082F01LogPositive
    q11EdgeS000G001082F01LogDown_exact q11EdgeS000G001082F01LogUp_exact q11EdgeS000G001082F01LogY_exact q11EdgeS000G001082F01LogH0_exact q11EdgeS000G001082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F01LogDown = N3.frac (1048655192359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082F01LogUp = N3.frac (131081899045) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G001082F01LogY = N3.frac (-50856435417) (2148166820135) := rfl
  have hBridge7 : q11EdgeS000G001082F01LogH0 = N3.frac (23022574403618995267359377698592859615052933167870925593737579362749889243115366309254010776069320079679053526830912920646724) (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875) := rfl
  have hBridge8 : q11EdgeS000G001082F01LogP6 = N3.frac (299330520449567691801755189691037063723894450911602309054201301382078283592335415118716100131796710038730590369889742856517568161) (9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048655192359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048655192358 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148166820135 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2148166820134 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50856435417 : Int) * 1 < (0 : Int) * 2148166820135 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50856435416 rfl
  have hBridge16 : q11EdgeS000G001082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082F01LogY) = N3.frac (50856435417) (2148166820135) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50856435417) (2148166820135))
  have hInt18 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50856435417 : Int) * (23022574403618995267359377698592859615052933167870925593737579362749889243115366309254010776069320079679053526830912920646724 : Int) * (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 : Int) = (-1170846068290726723888890840057797856790286976688244946849927584507601757816399638586874248481391425747299079774962399628020964978623908 : Int) * 2148166820135 * 23018272572280271048869247562097398185556891504684161617866207754990711702359828612367656214559958935438526867798057998046875 := rfl
  have hBridge22 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0) = N3.frac (-1170846068290726723888890840057797856790286976688244946849927584507601757816399638586874248481391425747299079774962399628020964978623908) (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1170846068290726723888890840057797856790286976688244946849927584507601757816399638586874248481391425747299079774962399628020964978623908 : Int) * (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 : Int) = (-2341692136581453447777781680115595713580573953376489893699855169015203515632799277173748496962782851494598159549924799256041929957247816 : Int) * 1 * 49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) = N3.frac (-2341692136581453447777781680115595713580573953376489893699855169015203515632799277173748496962782851494598159549924799256041929957247816) (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20743596513440438771685053602724320596887005921322817149899235663032306694082927063439625540464014737677258936321102222771044023947344090887805654966146240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50856435417 : Int) * (299330520449567691801755189691037063723894450911602309054201301382078283592335415118716100131796710038730590369889742856517568161 : Int) * (20743596513440438771685053602724320596887005921322817149899235663032306694082927063439625540464014737677258936321102222771044023947344090887805654966146240234375 : Int) = (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137 : Int) * 2148166820135 * 9656417890365154395451354080284317861332865671038937415628167607542930053758409463834023962276086874281945760754762772599360346533250357207275390625 := rfl
  have hBridge32 : ((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) = N3.frac (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137) (20743596513440438771685053602724320596887005921322817149899235663032306694082927063439625540464014737677258936321102222771044023947344090887805654966146240234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2148166820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50856435417 : Int) * (-50856435417 : Int) * (4614620687128917441418225 : Int) = (2586377023323491963889 : Int) * 2148166820135 * 2148166820135 := rfl
  have hBridge37 : (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) = N3.frac (2586377023323491963889) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082F01LogY ^ 2) = (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogY) := pow_two q11EdgeS000G001082F01LogY
  have hBridge39 : (q11EdgeS000G001082F01LogY ^ 2) = N3.frac (2586377023323491963889) (4614620687128917441418225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4614620687128917441418225 - (2586377023323491963889 : Int) * 1) * (4614620687128917441418225 : Int) = (4612034310105593949454336 : Int) * 1 * 4614620687128917441418225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2)) = N3.frac (4612034310105593949454336) (4614620687128917441418225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20743596513440438771685053602724320596887005921322817149899235663032306694082927063439625540464014737677258936321102222771044023947344090887805654966146240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4614620687128917441418225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20731970257450840721084339921110382639747395280156259872562787892618046788070989715495836800950639569741845408678285828548024937041941737874531129753600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4612034310105593949454336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137 : Int) * 4614620687128917441418225 * (20731970257450840721084339921110382639747395280156259872562787892618046788070989715495836800950639569741845408678285828548024937041941737874531129753600000000000 : Int) = (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137 : Int) * 20743596513440438771685053602724320596887005921322817149899235663032306694082927063439625540464014737677258936321102222771044023947344090887805654966146240234375 * (4612034310105593949454336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))) = N3.frac (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137) (20731970257450840721084339921110382639747395280156259872562787892618046788070989715495836800950639569741845408678285828548024937041941737874531129753600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20731970257450840721084339921110382639747395280156259872562787892618046788070989715495836800950639569741845408678285828548024937041941737874531129753600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137 : Int) * (10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000 : Int) = (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137 : Int) * 1 * 20731970257450840721084339921110382639747395280156259872562787892618046788070989715495836800950639569741845408678285828548024937041941737874531129753600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2)))) = N3.frac (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137) (10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G001082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G001082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G001082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((131081899045 : Int) * 1099511627776 - (1048655192359 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G001082F01LogUp - q11EdgeS000G001082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048655192359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048655192359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048655192359 : Int) = (1 : Int) * 1099511627776 * (1048655192359 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082F01LogUp - q11EdgeS000G001082F01LogDown) / q11EdgeS000G001082F01LogDown) = N3.frac (1) (1048655192359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22805167283195924793192773913221420903722134808171885859819066681879851466878088687045420481045703526716029949546114411402827430746135911661984242728960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2341692136581453447777781680115595713580573953376489893699855169015203515632799277173748496962782851494598159549924799256041929957247816 : Int) * 10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000 - (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137 : Int) * 49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125) * (22805167283195924793192773913221420903722134808171885859819066681879851466878088687045420481045703526716029949546114411402827430746135911661984242728960000000000 : Int) = (-1079996447761813793226162386485373428955645267754502659819150011741981911744035418839018028893949042898795959209682355413005733981698488033097812601164895080919 : Int) * 49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 * 10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) = N3.frac (-1079996447761813793226162386485373428955645267754502659819150011741981911744035418839018028893949042898795959209682355413005733981698488033097812601164895080919) (22805167283195924793192773913221420903722134808171885859819066681879851466878088687045420481045703526716029949546114411402827430746135911661984242728960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22805167283195924793192773913221420903722134808171885859819066681879851466878088687045420481045703526716029949546114411402827430746135911661984242728960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1079996447761813793226162386485373428955645267754502659819150011741981911744035418839018028893949042898795959209682355413005733981698488033097812601164895080919 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 22805167283195924793192773913221420903722134808171885859819066681879851466878088687045420481045703526716029949546114411402827430746135911661984242728960000000000) * (1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 : Int) = (3034636385274357355523965080207702887096959446111843850823098915183256844916166144403268345315000164204409624122356720968831284561707777303663916041880478530003162044261 : Int) * 22805167283195924793192773913221420903722134808171885859819066681879851466878088687045420481045703526716029949546114411402827430746135911661984242728960000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) + ((q11EdgeS000G001082F01LogK : Rat) * L2.lo)) = N3.frac (3034636385274357355523965080207702887096959446111843850823098915183256844916166144403268345315000164204409624122356720968831284561707777303663916041880478530003162044261) (1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2341692136581453447777781680115595713580573953376489893699855169015203515632799277173748496962782851494598159549924799256041929957247816 : Int) * 10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000 + (15222883281580437123685723171766810615027551662510579606403062836255017070751816795186870734310824572257777837808579848993222802705791958137 : Int) * 49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125) * (114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000 : Int) = (-5399982238809068965795908500232097528057140428993643465565143922134676807379309711797479768913205244999868639893573636475357557476703683487638161346297052325581 : Int) * 49447089396595996805045352722860868811424666307752570920150068516909674334118845605793417583954138274637160023366515778992659509423828125 * 10365985128725420360542169960555191319873697640078129936281393946309023394035494857747918400475319784870922704339142914274012468520970868937265564876800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) = N3.frac (-5399982238809068965795908500232097528057140428993643465565143922134676807379309711797479768913205244999868639893573636475357557476703683487638161346297052325581) (114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048655192359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5399982238809068965795908500232097528057140428993643465565143922134676807379309711797479768913205244999868639893573636475357557476703683487638161346297052325581 : Int) * 1048655192359 + (1 : Int) * 114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000) * (114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000 : Int) = (-5399982238700333666293435192070976105853506773644797215089874616093350639472859139380941647259877354232429608467818260569218533557476068042114323599097052325581 : Int) * 114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000 * 1048655192359 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) + ((q11EdgeS000G001082F01LogUp - q11EdgeS000G001082F01LogDown) / q11EdgeS000G001082F01LogDown)) = N3.frac (-5399982238700333666293435192070976105853506773644797215089874616093350639472859139380941647259877354232429608467818260569218533557476068042114323599097052325581) (114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5399982238700333666293435192070976105853506773644797215089874616093350639472859139380941647259877354232429608467818260569218533557476068042114323599097052325581 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000) * (1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 : Int) = (3034636385275419223690893596672740089585129124269970261976227022007280249568936645267054922722689906723964883860652693498422405024031397033658362213966905691255639435419 : Int) * 114025836415979623965963869566107104518610674040859429299095333409399257334390443435227102405228517633580149747730572057014137153730679558309921213644800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) + ((q11EdgeS000G001082F01LogUp - q11EdgeS000G001082F01LogDown) / q11EdgeS000G001082F01LogDown)) + ((q11EdgeS000G001082F01LogK : Rat) * L2.hi)) = N3.frac (3034636385275419223690893596672740089585129124269970261976227022007280249568936645267054922722689906723964883860652693498422405024031397033658362213966905691255639435419) (1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996423381642 : Int) * 1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 ≤ (3034636385274357355523965080207702887096959446111843850823098915183256844916166144403268345315000164204409624122356720968831284561707777303663916041880478530003162044261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355896286768458341304803604653658660972122309938355791169839722625803266748733956401508961489708324255156613181204210646263091651972868345881590577596353712511868993536 rfl
  have hInt115 : (3034636385274357355523965080207702887096959446111843850823098915183256844916166144403268345315000164204409624122356720968831284561707777303663916041880478530003162044261 : Int) * 1099511627776 < ((2996423381642 : Int)+1) * 1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757637271981342673987812309077856031592435053741912073079138142700361355657422717770630710436351418260274536698977157098015591489928299215738733774403646287488131006463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) + ((q11EdgeS000G001082F01LogK : Rat) * L2.lo))) = N3.frac (2996423381642) 1099511627776 := root129_rdn_cert (2996423381642 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996423381644 : Int)-1) * 1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 < (3034636385275419223690893596672740089585129124269970261976227022007280249568936645267054922722689906723964883860652693498422405024031397033658362213966905691255639435419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409899124721747754718059591086904182935168795611013855260049088588864117239371058818144466818171728176005983776736030147129217128694822894621008450366604977282318598143 rfl
  have hInt119 : (3034636385275419223690893596672740089585129124269970261976227022007280249568936645267054922722689906723964883860652693498422405024031397033658362213966905691255639435419 : Int) * 1099511627776 ≤ (2996423381644 : Int) * 1113533558749801015292615913731514692564557363680267864248977865326164622406156674172139671926059742515431149880181367744278683141901167561620324352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703634434028053260574556322644610509629388568069254008988928776737300505166785615353995205107888014339425166103445337597149466013206344666999315901633395022717681401856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) + ((q11EdgeS000G001082F01LogUp - q11EdgeS000G001082F01LogDown) / q11EdgeS000G001082F01LogDown)) + ((q11EdgeS000G001082F01LogK : Rat) * L2.hi))) = N3.frac (2996423381644) 1099511627776 := root129_rup_cert (2996423381644 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082F01LogPositive.lo = N3.frac (1498211690821) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G001082F01LogPositive.hi = N3.frac (749105845411) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996423381642 : Int) * 549755813888 = (1498211690821 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) + ((q11EdgeS000G001082F01LogK : Rat) * L2.lo))) = q11EdgeS000G001082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996423381644 : Int) * 274877906944 = (749105845411 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082F01LogY * q11EdgeS000G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F01LogY) * q11EdgeS000G001082F01LogP6) / ((1 : Rat) - (q11EdgeS000G001082F01LogY ^ 2))))) + ((q11EdgeS000G001082F01LogUp - q11EdgeS000G001082F01LogDown) / q11EdgeS000G001082F01LogDown)) + ((q11EdgeS000G001082F01LogK : Rat) * L2.hi))) = q11EdgeS000G001082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082F01LogValue : QI := ⟨((1498211690821 : Rat) / 549755813888), ((749105845411 : Rat) / 274877906944)⟩
theorem q11EdgeS000G001082F01LogValue_exact : logI q11EdgeS000G001082F01LogArgument = q11EdgeS000G001082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082F01LogArgument q11EdgeS000G001082F01LogK q11EdgeS000G001082F01LogPositive q11EdgeS000G001082F01LogValue q11EdgeS000G001082F01LogK_exact q11EdgeS000G001082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F01LogArgument = N3.frac (23843721655766162243495957800526621304033401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (23843721655766162243495957800526621304033401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23843721655766162243495957800526621304033400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F01LogPositive.lo = N3.frac (1498211690821) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G001082F01LogPositive.hi = N3.frac (749105845411) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G001082F01LogValue.lo = N3.frac (1498211690821) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G001082F01LogValue.hi = N3.frac (749105845411) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1498211690821 : Int) * 549755813888 = (1498211690821 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G001082F01LogPositive.lo = q11EdgeS000G001082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749105845411 : Int) * 274877906944 = (749105845411 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G001082F01LogPositive.hi = q11EdgeS000G001082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082F01AtanMagnitude : Rat := ((4883002233274531571701 : Rat) / 3293266175000000000)
def q11EdgeS000G001082F01AtanReduced : Rat := ((3293266175000000000 : Rat) / 4883002233274531571701)
def q11EdgeS000G001082F01AtanRatio : Rat := ((3293266175000000000 : Rat) / 4883002233274531571701)
def q11EdgeS000G001082F01AtanDown : Rat := ((741548801 : Rat) / 1099511627776)
def q11EdgeS000G001082F01AtanUp : Rat := ((370774401 : Rat) / 549755813888)
def q11EdgeS000G001082F01AtanIndex : Nat := 0
theorem q11EdgeS000G001082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082F01AtanArgument = q11EdgeS000G001082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082F01AtanArgument = N3.frac (4883002233274531571701) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (4883002233274531571701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883002233274531571701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082F01AtanMagnitude = N3.frac (4883002233274531571701) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883002233274531571701 : Int) * 3293266175000000000 = (4883002233274531571701 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082F01AtanArgument = q11EdgeS000G001082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082F01AtanMagnitude = q11EdgeS000G001082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G001082F01AtanMagnitude = N3.frac (4883002233274531571701) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (4883002233274531571701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4879708967099531571700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (4883002233274531571701 : Int) = (3293266175000000000 : Int) * 1 * (4883002233274531571701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082F01AtanMagnitude) = N3.frac (3293266175000000000) (4883002233274531571701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082F01AtanReduced = N3.frac (3293266175000000000) (4883002233274531571701) := rfl
  have hInt14 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 4883002233274531571701 = (3293266175000000000 : Int) * 4883002233274531571701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082F01AtanMagnitude) = q11EdgeS000G001082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082F01AtanIndex_exact : atIdx q11EdgeS000G001082F01AtanReduced = q11EdgeS000G001082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G001082F01AtanReduced = N3.frac (3293266175000000000) (4883002233274531571701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4883002233274531571701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883002233274531571700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 4883002233274531571701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4856656103874531571700 rfl
  have hBridge13 : q11EdgeS000G001082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082F01AtanIndex]
theorem q11EdgeS000G001082F01AtanRatio_exact : (q11EdgeS000G001082F01AtanReduced - (q11EdgeS000G001082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082F01AtanReduced * ((q11EdgeS000G001082F01AtanIndex : Rat) / 4)) = q11EdgeS000G001082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G001082F01AtanReduced = N3.frac (3293266175000000000) (4883002233274531571701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 4883002233274531571701) * (4883002233274531571701 : Int) = (3293266175000000000 : Int) * 4883002233274531571701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082F01AtanReduced - ((q11EdgeS000G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (4883002233274531571701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4883002233274531571701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082F01AtanReduced * ((q11EdgeS000G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082F01AtanReduced * ((q11EdgeS000G001082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (4883002233274531571701 : Int) = (3293266175000000000 : Int) * 4883002233274531571701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F01AtanReduced - ((q11EdgeS000G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F01AtanReduced * ((q11EdgeS000G001082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (4883002233274531571701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082F01AtanRatio = N3.frac (3293266175000000000) (4883002233274531571701) := rfl
  have hInt35 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4883002233274531571701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 4883002233274531571701 = (3293266175000000000 : Int) * 4883002233274531571701 := rfl
  have hBridge38 : ((q11EdgeS000G001082F01AtanReduced - ((q11EdgeS000G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F01AtanReduced * ((q11EdgeS000G001082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082F01AtanDown_exact : rdn q11EdgeS000G001082F01AtanRatio = q11EdgeS000G001082F01AtanDown := by
  have hBridge1 : q11EdgeS000G001082F01AtanRatio = N3.frac (3293266175000000000) (4883002233274531571701) := rfl
  have hInt2 : 0 < (4883002233274531571701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (741548801 : Int) * 4883002233274531571701 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408840085968477919499 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((741548801 : Int)+1) * 4883002233274531571701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3474162147306053652201 rfl
  have hBridge5 : (rdn q11EdgeS000G001082F01AtanRatio) = N3.frac (741548801) 1099511627776 := root129_rdn_cert (741548801 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (741548801 : Int) * 1099511627776 = (741548801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082F01AtanRatio) = q11EdgeS000G001082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082F01AtanUp_exact : rup q11EdgeS000G001082F01AtanRatio = q11EdgeS000G001082F01AtanUp := by
  have hBridge1 : q11EdgeS000G001082F01AtanRatio = N3.frac (3293266175000000000) (4883002233274531571701) := rfl
  have hInt2 : 0 < (4883002233274531571701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((741548802 : Int)-1) * 4883002233274531571701 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408840085968477919498 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (741548802 : Int) * 4883002233274531571701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3474162147306053652202 rfl
  have hBridge5 : (rup q11EdgeS000G001082F01AtanRatio) = N3.frac (741548802) 1099511627776 := root129_rup_cert (741548802 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F01AtanUp = N3.frac (370774401) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (741548802 : Int) * 549755813888 = (370774401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082F01AtanRatio) = q11EdgeS000G001082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082F01AtanH0 : Rat := ((1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G001082F01AtanH1 : Rat := ((352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G001082F01AtanH2 : Rat := ((174917802581996241213677244458075240180153552562974933598262890996874745299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G001082F01AtanH3 : Rat := ((144688610907579119867606216282218987881091643241535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G001082F01AtanH4 : Rat := ((13298179066709302540929527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G001082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F01AtanP1 : Rat := ((549894624264537601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G001082F01AtanP2 : Rat := ((302384097795036985341494190342835201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G001082F01AtanP3 : Rat := ((166279389840573055931702933205268832816590415610892801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G001082F01AtanP4 : Rat := ((91436142599318491420263722816019933435382905147726528655500355044710401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G001082F01AtanP5 : Rat := ((50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G001082F01AtanP6 : Rat := ((27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G001082F01AtanH6_exact : hsum (-q11EdgeS000G001082F01AtanDown ^ 2) 6 0 = q11EdgeS000G001082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge8 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (-549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082F01AtanH5_exact : hsum (-q11EdgeS000G001082F01AtanDown ^ 2) 5 1 = q11EdgeS000G001082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge8 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (-549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-549894624264537601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH6)) = q11EdgeS000G001082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F01AtanDown ^ 2) 5 0 q11EdgeS000G001082F01AtanH6 q11EdgeS000G001082F01AtanH5 q11EdgeS000G001082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_76916c1bad5c9351 : q11EdgeS000G001082F01AtanH4 = N3.frac (13298179066709302540929527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanH4_exact : hsum (-q11EdgeS000G001082F01AtanDown ^ 2) 4 2 = q11EdgeS000G001082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge8 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (-549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F01AtanH4 = N3.frac (13298179066709302540929527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76916c1bad5c9351
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-549894624264537601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-549894624264537601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH5) = N3.frac (-549894624264537601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-549894624264537601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298179066709302540929527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH5)) = N3.frac (13298179066709302540929527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298179066709302540929527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298179066709302540929527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH5)) = q11EdgeS000G001082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F01AtanDown ^ 2) 4 1 q11EdgeS000G001082F01AtanH5 q11EdgeS000G001082F01AtanH4 q11EdgeS000G001082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_35706067241bace2 : q11EdgeS000G001082F01AtanH3 = N3.frac (144688610907579119867606216282218987881091643241535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanH3_exact : hsum (-q11EdgeS000G001082F01AtanDown ^ 2) 3 3 = q11EdgeS000G001082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge8 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (-549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F01AtanH3 = N3.frac (144688610907579119867606216282218987881091643241535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_35706067241bace2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F01AtanH4 = N3.frac (13298179066709302540929527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76916c1bad5c9351
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-549894624264537601 : Int) * (13298179066709302540929527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7312597181290651226022384718723549382644727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH4) = N3.frac (-7312597181290651226022384718723549382644727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7312597181290651226022384718723549382644727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688610907579119867606216282218987881091643241535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH4)) = N3.frac (144688610907579119867606216282218987881091643241535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688610907579119867606216282218987881091643241535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688610907579119867606216282218987881091643241535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH4)) = q11EdgeS000G001082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F01AtanDown ^ 2) 3 2 q11EdgeS000G001082F01AtanH4 q11EdgeS000G001082F01AtanH3 q11EdgeS000G001082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_09e02756715a2812 : q11EdgeS000G001082F01AtanH2 = N3.frac (174917802581996241213677244458075240180153552562974933598262890996874745299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanH2_exact : hsum (-q11EdgeS000G001082F01AtanDown ^ 2) 2 4 = q11EdgeS000G001082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge8 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (-549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F01AtanH2 = N3.frac (174917802581996241213677244458075240180153552562974933598262890996874745299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09e02756715a2812
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F01AtanH3 = N3.frac (144688610907579119867606216282218987881091643241535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_35706067241bace2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-549894624264537601 : Int) * (144688610907579119867606216282218987881091643241535 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-11366212761483013841623094738577353470645542268651155224586218922505 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH3) = N3.frac (-11366212761483013841623094738577353470645542268651155224586218922505) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-11366212761483013841623094738577353470645542268651155224586218922505 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174917802581996241213677244458075240180153552562974933598262890996874745299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH3)) = N3.frac (174917802581996241213677244458075240180153552562974933598262890996874745299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174917802581996241213677244458075240180153552562974933598262890996874745299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174917802581996241213677244458075240180153552562974933598262890996874745299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH3)) = q11EdgeS000G001082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F01AtanDown ^ 2) 2 3 q11EdgeS000G001082F01AtanH3 q11EdgeS000G001082F01AtanH2 q11EdgeS000G001082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4403102690cc2d94 : q11EdgeS000G001082F01AtanH1 = N3.frac (352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanH1_exact : hsum (-q11EdgeS000G001082F01AtanDown ^ 2) 1 5 = q11EdgeS000G001082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge8 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (-549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F01AtanH1 = N3.frac (352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4403102690cc2d94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F01AtanH2 = N3.frac (174917802581996241213677244458075240180153552562974933598262890996874745299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09e02756715a2812
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-549894624264537601 : Int) * (174917802581996241213677244458075240180153552562974933598262890996874745299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-96186359328005388098841243440312874599804999163637966039078529855098186192927116194883487699 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH2) = N3.frac (-96186359328005388098841243440312874599804999163637966039078529855098186192927116194883487699) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-96186359328005388098841243440312874599804999163637966039078529855098186192927116194883487699 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH2)) = N3.frac (352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH2)) = q11EdgeS000G001082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F01AtanDown ^ 2) 1 4 q11EdgeS000G001082F01AtanH2 q11EdgeS000G001082F01AtanH1 q11EdgeS000G001082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_88bcb5cce2f7df5a : q11EdgeS000G001082F01AtanH0 = N3.frac (1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanH0_exact : hsum (-q11EdgeS000G001082F01AtanDown ^ 2) 0 6 = q11EdgeS000G001082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge8 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (-549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F01AtanH0 = N3.frac (1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88bcb5cce2f7df5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F01AtanH1 = N3.frac (352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4403102690cc2d94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-549894624264537601 : Int) * (352437764740590835589790482676732658596571646383848543403295826212136399655619497826672549461047341 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-193803632218660695860771942679809013227417049200796444606706657534944343084812093494141726880896700272374090535568941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH1) = N3.frac (-193803632218660695860771942679809013227417049200796444606706657534944343084812093494141726880896700272374090535568941) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-193803632218660695860771942679809013227417049200796444606706657534944343084812093494141726880896700272374090535568941 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH1)) = N3.frac (1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F01AtanDown ^ 2)) * q11EdgeS000G001082F01AtanH1)) = q11EdgeS000G001082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F01AtanDown ^ 2) 0 5 q11EdgeS000G001082F01AtanH1 q11EdgeS000G001082F01AtanH0 q11EdgeS000G001082F01AtanH1_exact hBridge33
theorem q11EdgeS000G001082F01AtanP0_exact : (q11EdgeS000G001082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ada52c211f5c0e5 : q11EdgeS000G001082F01AtanP1 = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanP1_exact : (q11EdgeS000G001082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G001082F01AtanP1 = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ada52c211f5c0e5
  have hBridge2 : q11EdgeS000G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge10 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (549894624264537601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F01AtanP0 * (q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (549894624264537601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (549894624264537601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F01AtanP0 * (q11EdgeS000G001082F01AtanDown ^ 2)) = q11EdgeS000G001082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01AtanDown ^ 2) 0 q11EdgeS000G001082F01AtanP0 q11EdgeS000G001082F01AtanP1 q11EdgeS000G001082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_93a7f49e293c13ee : q11EdgeS000G001082F01AtanP2 = N3.frac (302384097795036985341494190342835201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanP2_exact : (q11EdgeS000G001082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G001082F01AtanP2 = N3.frac (302384097795036985341494190342835201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93a7f49e293c13ee
  have hBridge2 : q11EdgeS000G001082F01AtanP1 = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ada52c211f5c0e5
  have hBridge3 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge10 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (549894624264537601 : Int) * (549894624264537601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (302384097795036985341494190342835201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F01AtanP1 * (q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (302384097795036985341494190342835201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302384097795036985341494190342835201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (302384097795036985341494190342835201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F01AtanP1 * (q11EdgeS000G001082F01AtanDown ^ 2)) = q11EdgeS000G001082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01AtanDown ^ 2) 1 q11EdgeS000G001082F01AtanP1 q11EdgeS000G001082F01AtanP2 q11EdgeS000G001082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_deb0a9c388a0536d : q11EdgeS000G001082F01AtanP3 = N3.frac (166279389840573055931702933205268832816590415610892801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanP3_exact : (q11EdgeS000G001082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G001082F01AtanP3 = N3.frac (166279389840573055931702933205268832816590415610892801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_deb0a9c388a0536d
  have hBridge2 : q11EdgeS000G001082F01AtanP2 = N3.frac (302384097795036985341494190342835201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93a7f49e293c13ee
  have hBridge3 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge10 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302384097795036985341494190342835201 : Int) * (549894624264537601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (166279389840573055931702933205268832816590415610892801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F01AtanP2 * (q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (166279389840573055931702933205268832816590415610892801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166279389840573055931702933205268832816590415610892801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (166279389840573055931702933205268832816590415610892801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F01AtanP2 * (q11EdgeS000G001082F01AtanDown ^ 2)) = q11EdgeS000G001082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01AtanDown ^ 2) 2 q11EdgeS000G001082F01AtanP2 q11EdgeS000G001082F01AtanP3 q11EdgeS000G001082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7352b2f6ce709df : q11EdgeS000G001082F01AtanP4 = N3.frac (91436142599318491420263722816019933435382905147726528655500355044710401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanP4_exact : (q11EdgeS000G001082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G001082F01AtanP4 = N3.frac (91436142599318491420263722816019933435382905147726528655500355044710401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7352b2f6ce709df
  have hBridge2 : q11EdgeS000G001082F01AtanP3 = N3.frac (166279389840573055931702933205268832816590415610892801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_deb0a9c388a0536d
  have hBridge3 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge10 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166279389840573055931702933205268832816590415610892801 : Int) * (549894624264537601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (91436142599318491420263722816019933435382905147726528655500355044710401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F01AtanP3 * (q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (91436142599318491420263722816019933435382905147726528655500355044710401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91436142599318491420263722816019933435382905147726528655500355044710401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (91436142599318491420263722816019933435382905147726528655500355044710401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F01AtanP3 * (q11EdgeS000G001082F01AtanDown ^ 2)) = q11EdgeS000G001082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01AtanDown ^ 2) 3 q11EdgeS000G001082F01AtanP3 q11EdgeS000G001082F01AtanP4 q11EdgeS000G001082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3e18be61fae31da2 : q11EdgeS000G001082F01AtanP5 = N3.frac (50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanP5_exact : (q11EdgeS000G001082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G001082F01AtanP5 = N3.frac (50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e18be61fae31da2
  have hBridge2 : q11EdgeS000G001082F01AtanP4 = N3.frac (91436142599318491420263722816019933435382905147726528655500355044710401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7352b2f6ce709df
  have hBridge3 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge10 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91436142599318491420263722816019933435382905147726528655500355044710401 : Int) * (549894624264537601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F01AtanP4 * (q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F01AtanP4 * (q11EdgeS000G001082F01AtanDown ^ 2)) = q11EdgeS000G001082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01AtanDown ^ 2) 4 q11EdgeS000G001082F01AtanP4 q11EdgeS000G001082F01AtanP5 q11EdgeS000G001082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b40d0fca1ac3d19c : q11EdgeS000G001082F01AtanP6 = N3.frac (27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanP6_exact : (q11EdgeS000G001082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G001082F01AtanP6 = N3.frac (27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b40d0fca1ac3d19c
  have hBridge2 : q11EdgeS000G001082F01AtanP5 = N3.frac (50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e18be61fae31da2
  have hBridge3 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (741548801 : Int) * (741548801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (549894624264537601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F01AtanDown ^ 2) = (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanDown) := pow_two q11EdgeS000G001082F01AtanDown
  have hBridge10 : (q11EdgeS000G001082F01AtanDown ^ 2) = N3.frac (549894624264537601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50280243278850922303710763794011150494033788481412626174031719763761348524960161220288001 : Int) * (549894624264537601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F01AtanP5 * (q11EdgeS000G001082F01AtanDown ^ 2)) = N3.frac (27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F01AtanP5 * (q11EdgeS000G001082F01AtanDown ^ 2)) = q11EdgeS000G001082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F01AtanDown ^ 2) 5 q11EdgeS000G001082F01AtanP5 q11EdgeS000G001082F01AtanP6 q11EdgeS000G001082F01AtanP5_exact hBridge19
def q11EdgeS000G001082F01AtanSeries : QI := ⟨((14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Rat) / (6435 * 2 ^ 520)), ((14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G001082F01AtanShifted : QI := ⟨((14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Rat) / (6435 * 2 ^ 520)), ((14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G001082F01AtanPositive : QI := ⟨((661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901 : Rat) / (122737884521484375 * 2 ^ 520)), ((661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G001082F01AtanValue : QI := ⟨((1726367277489 : Rat) / 1099511627776), ((1726367277491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ce13fb2fc638969f : q11EdgeS000G001082F01AtanSeries.lo = N3.frac (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1859c4f8c79db5eb : q11EdgeS000G001082F01AtanSeries.hi = N3.frac (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanSeries_exact : atser q11EdgeS000G001082F01AtanRatio = q11EdgeS000G001082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082F01AtanRatio q11EdgeS000G001082F01AtanDown q11EdgeS000G001082F01AtanUp q11EdgeS000G001082F01AtanH0 q11EdgeS000G001082F01AtanP6 q11EdgeS000G001082F01AtanSeries
    q11EdgeS000G001082F01AtanDown_exact q11EdgeS000G001082F01AtanUp_exact q11EdgeS000G001082F01AtanH0_exact q11EdgeS000G001082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F01AtanDown = N3.frac (741548801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082F01AtanUp = N3.frac (370774401) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G001082F01AtanH0 = N3.frac (1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88bcb5cce2f7df5a
  have hBridge7 : q11EdgeS000G001082F01AtanP6 = N3.frac (27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b40d0fca1ac3d19c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (741548801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741548801 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (741548801 : Int) * (1278213495849387533218984129369548197984191140033416438054731774780963037953993306529580955731941345664071797752419473652179 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (947857685269131801842885351572017352126887556846603059573177119965425178420101229619036228755455182279518990401221155535824428487379 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanH0) = N3.frac (947857685269131801842885351572017352126887556846603059573177119965425178420101229619036228755455182279518990401221155535824428487379) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (741548801 : Int) * (27648835485753270006935841284121613904669492279223590276636060322755075217075636344527501151394844313625601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20502960803506589955472534788166683129192590300937010580554728845702699043887252857596391390342966278350732384454401 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanP6) = N3.frac (20502960803506589955472534788166683129192590300937010580554728845702699043887252857596391390342966278350732384454401) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20502960803506589955472534788166683129192590300937010580554728845702699043887252857596391390342966278350732384454401 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20502960803506589955472534788166683129192590300937010580554728845702699043887252857596391390342966278350732384454401 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanP6) / (13 : Rat)) = N3.frac (20502960803506589955472534788166683129192590300937010580554728845702699043887252857596391390342966278350732384454401) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((947857685269131801842885351572017352126887556846603059573177119965425178420101229619036228755455182279518990401221155535824428487379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20502960803506589955472534788166683129192590300937010580554728845702699043887252857596391390342966278350732384454401 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanH0) - ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanP6) / (13 : Rat))) = N3.frac (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((947857685269131801842885351572017352126887556846603059573177119965425178420101229619036228755455182279518990401221155535824428487379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20502960803506589955472534788166683129192590300937010580554728845702699043887252857596391390342966278350732384454401 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (14896565177546135015370472824253655562989795501040468939983089324357098323674145852158365370333192393679834936414969371753553487169737027991516898014146513647 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanH0) + ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanP6) / (13 : Rat))) = N3.frac (14896565177546135015370472824253655562989795501040468939983089324357098323674145852158365370333192393679834936414969371753553487169737027991516898014146513647) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((370774401 : Int) * 1099511627776 - (741548801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G001082F01AtanUp - q11EdgeS000G001082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((14896565177546135015370472824253655562989795501040468939983089324357098323674145852158365370333192393679834936414969371753553487169737027991516898014146513647 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanH0) + ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F01AtanUp - q11EdgeS000G001082F01AtanDown)) = N3.frac (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082F01AtanSeries.lo = N3.frac (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce13fb2fc638969f
  have hBridge52 : q11EdgeS000G001082F01AtanSeries.hi = N3.frac (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1859c4f8c79db5eb
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanH0) - ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanP6) / (13 : Rat))) = q11EdgeS000G001082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanH0) + ((q11EdgeS000G001082F01AtanDown * q11EdgeS000G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F01AtanUp - q11EdgeS000G001082F01AtanDown)) = q11EdgeS000G001082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cc16d0b017131ade : q11EdgeS000G001082F01AtanShifted.lo = N3.frac (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66956e92c2e98566 : q11EdgeS000G001082F01AtanShifted.hi = N3.frac (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanShifted_exact : atanS q11EdgeS000G001082F01AtanReduced = q11EdgeS000G001082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082F01AtanReduced q11EdgeS000G001082F01AtanRatio q11EdgeS000G001082F01AtanIndex q11EdgeS000G001082F01AtanSeries q11EdgeS000G001082F01AtanShifted
    q11EdgeS000G001082F01AtanIndex_exact q11EdgeS000G001082F01AtanRatio_exact q11EdgeS000G001082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F01AtanSeries.lo = N3.frac (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce13fb2fc638969f
  have hBridge5 : q11EdgeS000G001082F01AtanSeries.hi = N3.frac (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1859c4f8c79db5eb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082F01AtanSeries.lo) = N3.frac (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082F01AtanSeries.hi) = N3.frac (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082F01AtanShifted.lo = N3.frac (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc16d0b017131ade
  have hBridge17 : q11EdgeS000G001082F01AtanShifted.hi = N3.frac (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66956e92c2e98566
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082F01AtanSeries.lo) = q11EdgeS000G001082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082F01AtanSeries.hi) = q11EdgeS000G001082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e2e6486a114b6026 : q11EdgeS000G001082F01AtanPositive.lo = N3.frac (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7e725c62f7ff29e : q11EdgeS000G001082F01AtanPositive.hi = N3.frac (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F01AtanPositive_exact : atanP q11EdgeS000G001082F01AtanMagnitude = q11EdgeS000G001082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082F01AtanMagnitude q11EdgeS000G001082F01AtanReduced q11EdgeS000G001082F01AtanShifted q11EdgeS000G001082F01AtanPositive
    q11EdgeS000G001082F01AtanReduced_exact q11EdgeS000G001082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F01AtanMagnitude = N3.frac (4883002233274531571701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (4883002233274531571701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4879708967099531571700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082F01AtanShifted.lo = N3.frac (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc16d0b017131ade
  have hBridge24 : q11EdgeS000G001082F01AtanShifted.hi = N3.frac (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66956e92c2e98566
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (14896565197634586936653882833194233736708820678532697988032178680135773358863412991463557135807362166893405770828455673519805105501944751487737013960123796207 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F01AtanShifted.hi) = N3.frac (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (14896565177546135015370472824253655562969497569844997415927171514916813307376245187760437729858443212122589264361520991424533059693297491375949672953536656657 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F01AtanShifted.lo) = N3.frac (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082F01AtanPositive.lo = N3.frac (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e6486a114b6026
  have hBridge46 : q11EdgeS000G001082F01AtanPositive.hi = N3.frac (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7e725c62f7ff29e
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F01AtanShifted.hi) = q11EdgeS000G001082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F01AtanShifted.lo) = q11EdgeS000G001082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082F01AtanValue_exact : atanI q11EdgeS000G001082F01AtanArgument = q11EdgeS000G001082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082F01AtanArgument q11EdgeS000G001082F01AtanMagnitude q11EdgeS000G001082F01AtanPositive q11EdgeS000G001082F01AtanValue
    q11EdgeS000G001082F01AtanMagnitude_exact q11EdgeS000G001082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F01AtanArgument = N3.frac (4883002233274531571701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (4883002233274531571701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883002233274531571701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F01AtanPositive.lo = N3.frac (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e6486a114b6026
  have hBridge10 : q11EdgeS000G001082F01AtanPositive.hi = N3.frac (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7e725c62f7ff29e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1726367277489 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106400733750511018502061218979123428098383340572474449678563744247033607761747524095528717143602563295085546808264269865151144739431721738774573289224069988587535535676850176 rfl
  have hInt13 : (661469384237666806302416061236500115769455521933051815953176136450003791910312470871835357127061351393445376136178831028334389993287568238055578746699634470608682446971749901 : Int) * 1099511627776 < ((1726367277489 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314884637485722440168636295002588582791898490753267988727935854826938811835534091117948143738741301730233569438952711273735116178023728347188808211528621211412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G001082F01AtanPositive.lo) = N3.frac (1726367277489) 1099511627776 := root129_rdn_cert (1726367277489 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1726367277491 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106400736066551839932898716850414330325151256494763687639423552992294326283755938095979684739856117257750893846081213134518402819783437475846119597188578403696921888300204031 rfl
  have hInt17 : (661469384238049963117596283602190189964621359263181622737899934201550163099909039908383028356783540546988705274469390507767307139118086875975652967794758308020272730940357107 : Int) * 1099511627776 ≤ (1726367277491 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314884635169681618737798797131297680565130574830978750767076046081678093313525677117497176142487747767568222401135768004367858097672012610117261903564112796303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G001082F01AtanPositive.hi) = N3.frac (1726367277491) 1099511627776 := root129_rup_cert (1726367277491 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082F01AtanValue.lo = N3.frac (1726367277489) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082F01AtanValue.hi = N3.frac (1726367277491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726367277489 : Int) * 1099511627776 = (1726367277489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082F01AtanPositive.lo) = q11EdgeS000G001082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726367277491 : Int) * 1099511627776 = (1726367277491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082F01AtanPositive.hi) = q11EdgeS000G001082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082F01 : EV := ⟨⟨((1562028880643 : Rat) / 1099511627776), ((195253610081 : Rat) / 137438953472)⟩, ⟨((1498211690821 : Rat) / 1099511627776), ((749105845411 : Rat) / 549755813888)⟩, ⟨((1726367277489 : Rat) / 1099511627776), ((1726367277491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082F01AtU_exact : edge q11EdgeS000G001082F01U q11EdgeS000G001082Y = q11EdgeS000G001082F01 := by
  refine q11Edge082_exact q11EdgeS000G001082F01U q11EdgeS000G001082Y q11EdgeS000G001082F01LogArgument q11EdgeS000G001082F01AtanArgument q11EdgeS000G001082F01LogValue q11EdgeS000G001082F01AtanValue q11EdgeS000G001082F01
    q11EdgeS000G001082F01LogArgument_exact q11EdgeS000G001082F01AtanArgument_exact q11EdgeS000G001082F01LogValue_exact q11EdgeS000G001082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F01U = N3.frac (4883002233274531571701) (1250001654522545245000) := rfl
  have hBridge5 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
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
  have hInt17 : 0 < (1250001654522545245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250001654522545244999 rfl
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (4883002233274531571701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883002233274531571701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082F01LogValue.lo = N3.frac (1498211690821) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G001082F01LogValue.hi = N3.frac (749105845411) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1498211690821 : Int) * (1099511627776 : Int) = (1498211690821 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.lo) = N3.frac (1498211690821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749105845411 : Int) * (549755813888 : Int) = (749105845411 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.hi) = N3.frac (749105845411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082F01AtanValue.lo = N3.frac (1726367277489) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082F01AtanValue.hi = N3.frac (1726367277491) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1498211690821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398700063045 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.lo) - (1 : Rat)) = N3.frac (398700063045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (16169310045726787228477161472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4883002233274531571701 : Int) * (398700063045 : Int) * (16169310045726787228477161472000 : Int) = (22904156450063900405059195739877 : Int) * 1250001654522545245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.lo) - (1 : Rat))) = N3.frac (22904156450063900405059195739877) (16169310045726787228477161472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1726367277489 : Int) * (4294972980896177857564246016 : Int) = (17766834251816758233046875 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082F01AtanValue.lo) = N3.frac (17766834251816758233046875) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (16169310045726787228477161472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (274878270777355382884111745024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((22904156450063900405059195739877 : Int) * 4294972980896177857564246016 + (17766834251816758233046875 : Int) * 16169310045726787228477161472000) * (274878270777355382884111745024000 : Int) = (390507737043202579412921327577909 : Int) * 16169310045726787228477161472000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F01AtanValue.lo)) = N3.frac (390507737043202579412921327577909) (274878270777355382884111745024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749105845411 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199350031523 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.hi) - (1 : Rat)) = N3.frac (199350031523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4883002233274531571701 : Int) * (199350031523 : Int) * (687195676943388457210279362560000 : Int) = (973426649130157268331653084730623 : Int) * 1250001654522545245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.hi) - (1 : Rat))) = N3.frac (973426649130157268331653084730623) (687195676943388457210279362560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (252645469464481050444955648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1726367277491 : Int) * (252645469464481050444955648 : Int) = (1045107897166902420390625 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082F01AtanValue.hi) = N3.frac (1045107897166902420390625) (252645469464481050444955648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (252645469464481050444955648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((973426649130157268331653084730623 : Int) * 252645469464481050444955648 + (1045107897166902420390625 : Int) * 687195676943388457210279362560000) * (687195676943388457210279362560000 : Int) = (976269342610451242915115584730623 : Int) * 687195676943388457210279362560000 * 252645469464481050444955648 := rfl
  have hBridge77 : ((q11EdgeS000G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F01AtanValue.hi)) = N3.frac (976269342610451242915115584730623) (687195676943388457210279362560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274878270777355382884111745024000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1562028880643 : Int) * 274878270777355382884111745024000 ≤ (390507737043202579412921327577909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57955128143285263445498877968384 rfl
  have hInt80 : (390507737043202579412921327577909 : Int) * 1099511627776 < ((1562028880643 : Int)+1) * 274878270777355382884111745024000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216923142634070119438612867055615 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F01AtanValue.lo))) = N3.frac (1562028880643) 1099511627776 := root129_rdn_cert (1562028880643 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687195676943388457210279362560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1562028880648 : Int)-1) * 687195676943388457210279362560000 < (976269342610451242915115584730623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84184964008194960591864828264447 rfl
  have hInt84 : (976269342610451242915115584730623 : Int) * 1099511627776 ≤ (1562028880648 : Int) * 687195676943388457210279362560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 603010712935193496618414534295552 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F01AtanValue.hi))) = N3.frac (1562028880648) 1099511627776 := root129_rup_cert (1562028880648 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082F01.g.lo = N3.frac (1562028880643) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1562028880643 : Int) * 1099511627776 = (1562028880643 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F01AtanValue.lo))) = q11EdgeS000G001082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082F01.g.hi = N3.frac (195253610081) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1562028880648 : Int) * 137438953472 = (195253610081 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F01AtanValue.hi))) = q11EdgeS000G001082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082F01.l.lo = N3.frac (1498211690821) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1498211690821 : Int) * 1099511627776 = (1498211690821 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.lo) = q11EdgeS000G001082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082F01.l.hi = N3.frac (749105845411) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749105845411 : Int) * 549755813888 = (749105845411 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F01LogValue.hi) = q11EdgeS000G001082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082F01.a.lo = N3.frac (1726367277489) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726367277489 : Int) * 1099511627776 = (1726367277489 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082F01AtanValue.lo = q11EdgeS000G001082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082F01.a.hi = N3.frac (1726367277491) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726367277491 : Int) * 1099511627776 = (1726367277491 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082F01AtanValue.hi = q11EdgeS000G001082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082F01_exact : edge (q11EdgeS000G001082X + frequencyEdge 1) q11EdgeS000G001082Y = q11EdgeS000G001082F01 := by
  rw [q11EdgeS000G001082F01U_exact]
  exact q11EdgeS000G001082F01AtU_exact

end Li2Lean.P0.Q11Data
end
