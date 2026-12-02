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
def q11EdgeS000G001082E2U : Rat := ((507996442445623214201 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082E2LogArgument : Rat := ((258071231139508777902628794718830328068401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082E2AtanArgument : Rat := ((507996442445623214201 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082E2U_exact : q11EdgeS000G001082X - 2 = q11EdgeS000G001082E2U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 1 - (2 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (507996442445623214201 : Int) * 1250001654522545245000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082X - (2 : Rat)) = N3.frac (507996442445623214201) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082E2U = N3.frac (507996442445623214201) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (507996442445623214201 : Int) * 1250001654522545245000 = (507996442445623214201 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X - (2 : Rat)) = q11EdgeS000G001082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082E2LogArgument_exact : q11EdgeS000G001082E2U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082E2LogArgument := by
  have hBridge1 : q11EdgeS000G001082E2U = N3.frac (507996442445623214201) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507996442445623214201 : Int) * (507996442445623214201 : Int) * (1562504136309100557352723993072110025000000 : Int) = (258060385537409378772003794718830328068401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082E2U * q11EdgeS000G001082E2U) = N3.frac (258060385537409378772003794718830328068401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2U ^ 2) = (q11EdgeS000G001082E2U * q11EdgeS000G001082E2U) := pow_two q11EdgeS000G001082E2U
  have hBridge8 : (q11EdgeS000G001082E2U ^ 2) = N3.frac (258060385537409378772003794718830328068401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((258060385537409378772003794718830328068401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (258071231139508777902628794718830328068401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082E2U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (258071231139508777902628794718830328068401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082E2LogArgument = N3.frac (258071231139508777902628794718830328068401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258071231139508777902628794718830328068401 : Int) * 1562504136309100557352723993072110025000000 = (258071231139508777902628794718830328068401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082E2U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082E2AtanArgument_exact : q11EdgeS000G001082E2U / q11EdgeS000G001082Y = q11EdgeS000G001082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G001082E2U = N3.frac (507996442445623214201) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (507996442445623214201 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (507996442445623214201 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082E2U / q11EdgeS000G001082Y) = N3.frac (507996442445623214201) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082E2AtanArgument = N3.frac (507996442445623214201) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (507996442445623214201 : Int) * 3293266175000000000 = (507996442445623214201 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082E2U / q11EdgeS000G001082Y) = q11EdgeS000G001082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082E2LogK : Int := -3
def q11EdgeS000G001082E2LogDown : Rat := ((1452808029565 : Rat) / 1099511627776)
def q11EdgeS000G001082E2LogUp : Rat := ((726404014783 : Rat) / 549755813888)
def q11EdgeS000G001082E2LogY : Rat := ((353296401789 : Rat) / 2552319657341)
theorem q11EdgeS000G001082E2LogK_exact : logRed q11EdgeS000G001082E2LogArgument = q11EdgeS000G001082E2LogK := by
  have hBridge1 : q11EdgeS000G001082E2LogArgument = N3.frac (258071231139508777902628794718830328068401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-298718687637436793045345778226025703508399 : Int) * 258071231139508777902628794718830328068401 + (49337917059901655359869375763358189666022 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082E2LogArgument.num = (258071231139508777902628794718830328068401 : Int) ∧ q11EdgeS000G001082E2LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (-298718687637436793045345778226025703508399) (49337917059901655359869375763358189666022) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 258071231139508777902628794718830328068401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (258071231139508777902628794718830328068401 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 258071231139508777902628794718830328068401 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195313017038637569669090499134013753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258071231139508777902628794718830328068401 : Int) * 8 * (195313017038637569669090499134013753125000 : Int) = (258071231139508777902628794718830328068401 : Int) * 1562504136309100557352723993072110025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G001082E2LogArgument / pow2z (-3 : Int)) = N3.frac (258071231139508777902628794718830328068401) (195313017038637569669090499134013753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (195313017038637569669090499134013753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195313017038637569669090499134013753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (258071231139508777902628794718830328068401 : Int) * 3 ≤ (4 : Int) * 195313017038637569669090499134013753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7038374736023944968475612379564028294797 rfl
  have hBridge43 : (q11EdgeS000G001082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (195313017038637569669090499134013753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195313017038637569669090499134013753124999 rfl
  have hInt46 : (2 : Int) * 195313017038637569669090499134013753125000 ≤ (258071231139508777902628794718830328068401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383587659341251194369705385888463477955203 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G001082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 258071231139508777902628794718830328068401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G001082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G001082E2LogDown_exact : rdn (q11EdgeS000G001082E2LogArgument / pow2z q11EdgeS000G001082E2LogK) = q11EdgeS000G001082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G001082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G001082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G001082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G001082E2LogArgument = N3.frac (258071231139508777902628794718830328068401) (1562504136309100557352723993072110025000000) := rfl
  have hInt11 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195313017038637569669090499134013753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (258071231139508777902628794718830328068401 : Int) * 8 * (195313017038637569669090499134013753125000 : Int) = (258071231139508777902628794718830328068401 : Int) * 1562504136309100557352723993072110025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082E2LogArgument / pow2z q11EdgeS000G001082E2LogK) = N3.frac (258071231139508777902628794718830328068401) (195313017038637569669090499134013753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (195313017038637569669090499134013753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1452808029565 : Int) * 195313017038637569669090499134013753125000 ≤ (258071231139508777902628794718830328068401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59316673628068178241226706102074238881176 rfl
  have hInt19 : (258071231139508777902628794718830328068401 : Int) * 1099511627776 < ((1452808029565 : Int)+1) * 195313017038637569669090499134013753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135996343410569391427863793031939514243823 rfl
  have hBridge20 : (rdn (q11EdgeS000G001082E2LogArgument / pow2z q11EdgeS000G001082E2LogK)) = N3.frac (1452808029565) 1099511627776 := root129_rdn_cert (1452808029565 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G001082E2LogDown = N3.frac (1452808029565) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1452808029565 : Int) * 1099511627776 = (1452808029565 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G001082E2LogArgument / pow2z q11EdgeS000G001082E2LogK)) = q11EdgeS000G001082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G001082E2LogUp_exact : rup (q11EdgeS000G001082E2LogArgument / pow2z q11EdgeS000G001082E2LogK) = q11EdgeS000G001082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G001082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G001082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G001082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G001082E2LogArgument = N3.frac (258071231139508777902628794718830328068401) (1562504136309100557352723993072110025000000) := rfl
  have hInt18 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195313017038637569669090499134013753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258071231139508777902628794718830328068401 : Int) * 8 * (195313017038637569669090499134013753125000 : Int) = (258071231139508777902628794718830328068401 : Int) * 1562504136309100557352723993072110025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G001082E2LogArgument / pow2z q11EdgeS000G001082E2LogK) = N3.frac (258071231139508777902628794718830328068401) (195313017038637569669090499134013753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (195313017038637569669090499134013753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1452808029566 : Int)-1) * 195313017038637569669090499134013753125000 < (258071231139508777902628794718830328068401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59316673628068178241226706102074238881175 rfl
  have hInt26 : (258071231139508777902628794718830328068401 : Int) * 1099511627776 ≤ (1452808029566 : Int) * 195313017038637569669090499134013753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135996343410569391427863793031939514243824 rfl
  have hBridge27 : (rup (q11EdgeS000G001082E2LogArgument / pow2z q11EdgeS000G001082E2LogK)) = N3.frac (1452808029566) 1099511627776 := root129_rup_cert (1452808029566 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G001082E2LogUp = N3.frac (726404014783) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1452808029566 : Int) * 549755813888 = (726404014783 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G001082E2LogArgument / pow2z q11EdgeS000G001082E2LogK)) = q11EdgeS000G001082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G001082E2LogY_exact : logCoordinate q11EdgeS000G001082E2LogDown = q11EdgeS000G001082E2LogY := by
  have hBridge1 : q11EdgeS000G001082E2LogDown = N3.frac (1452808029565) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1452808029565 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (353296401789 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082E2LogDown - (1 : Rat)) = N3.frac (353296401789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1452808029565 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2552319657341 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082E2LogDown + (1 : Rat)) = N3.frac (2552319657341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353296401789 : Int) * 1099511627776 * (2552319657341 : Int) = (353296401789 : Int) * 1099511627776 * (2552319657341 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082E2LogDown - (1 : Rat)) / (q11EdgeS000G001082E2LogDown + (1 : Rat))) = N3.frac (353296401789) (2552319657341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082E2LogDown = ((q11EdgeS000G001082E2LogDown - (1 : Rat)) / (q11EdgeS000G001082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082E2LogDown = N3.frac (353296401789) (2552319657341) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt23 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353296401789 : Int) * 2552319657341 = (353296401789 : Int) * 2552319657341 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082E2LogDown = q11EdgeS000G001082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082E2LogH0 : Rat := ((4545780518587807091547860316114210576849038163826320935592296400887779869397000398841884188130912543400666080991623099077774572 : Rat) / 4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385)
def q11EdgeS000G001082E2LogH1 : Rat := ((701413530983856602391057915292243727134380602946761501575453268505158294286162107283511129209554610241 : Rat) / 2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755)
def q11EdgeS000G001082E2LogH2 : Rat := ((21582083044246073073137319401516793734641269349719746749058457064837227689312 : Rat) / 106431729986462831122211481576048950603815047431769254537138124981687558845785)
def q11EdgeS000G001082E2LogH3 : Rat := ((473867909384233586841254649417586740717836365982311 : Rat) / 3267615793181839589477536947371629916960878398139997)
def q11EdgeS000G001082E2LogH4 : Rat := ((72781057093395566908697780 : Rat) / 644919227691678685863837819)
def q11EdgeS000G001082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082E2LogP1 : Rat := ((124818347517054522400521 : Rat) / 6514335633249279655190281)
def q11EdgeS000G001082E2LogP2 : Rat := ((15579619876888190857160385452404872572341071441 : Rat) / 42436568742621293369838142173657531389102316858961)
def q11EdgeS000G001082E2LogP3 : Rat := ((1944622407977040401237359729856991836954940337619903109440724476620761 : Rat) / 276446051912890470447302549548179092477441681640959102693865259692694958041)
def q11EdgeS000G001082E2LogP4 : Rat := ((242724555508329607240583719226959709688453765402029059756158602556292228791223162231865816481 : Rat) / 1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521)
def q11EdgeS000G001082E2LogP5 : Rat := ((30296477920361275430167004936000665366396377998130418157903403735822474290194339322303571649779101975992305764786601 : Rat) / 11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401)
def q11EdgeS000G001082E2LogP6 : Rat := ((3781556309606422963535488458048807355855128855189764466457371806463044078172388631616108676103894581765427088806367179984541709277816219121 : Rat) / 76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681)
theorem q11EdgeS000G001082E2LogH6_exact : hsum (q11EdgeS000G001082E2LogY ^ 2) 6 0 = q11EdgeS000G001082E2LogH6 := by
  have hBridge1 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt2 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge6 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge8 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082E2LogH5_exact : hsum (q11EdgeS000G001082E2LogY ^ 2) 5 1 = q11EdgeS000G001082E2LogH5 := by
  have hBridge1 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt2 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge6 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge8 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124818347517054522400521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6514335633249279655190281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH6)) = q11EdgeS000G001082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 5 0 q11EdgeS000G001082E2LogH6 q11EdgeS000G001082E2LogH5 q11EdgeS000G001082E2LogH6_exact hBridge32
theorem q11EdgeS000G001082E2LogH4_exact : hsum (q11EdgeS000G001082E2LogY ^ 2) 4 2 = q11EdgeS000G001082E2LogH4 := by
  have hBridge1 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt2 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge6 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge8 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E2LogH4 = N3.frac (72781057093395566908697780) (644919227691678685863837819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71657691965742076207093091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124818347517054522400521 : Int) * (1 : Int) * (71657691965742076207093091 : Int) = (124818347517054522400521 : Int) * 6514335633249279655190281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH5) = N3.frac (124818347517054522400521) (71657691965742076207093091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71657691965742076207093091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (644919227691678685863837819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71657691965742076207093091 + (124818347517054522400521 : Int) * 9) * (644919227691678685863837819 : Int) = (72781057093395566908697780 : Int) * 9 * 71657691965742076207093091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH5)) = N3.frac (72781057093395566908697780) (644919227691678685863837819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644919227691678685863837819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644919227691678685863837819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72781057093395566908697780 : Int) * 644919227691678685863837819 = (72781057093395566908697780 : Int) * 644919227691678685863837819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH5)) = q11EdgeS000G001082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 4 1 q11EdgeS000G001082E2LogH5 q11EdgeS000G001082E2LogH4 q11EdgeS000G001082E2LogH5_exact hBridge32
theorem q11EdgeS000G001082E2LogH3_exact : hsum (q11EdgeS000G001082E2LogY ^ 2) 3 3 = q11EdgeS000G001082E2LogH3 := by
  have hBridge1 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt2 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge6 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge8 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E2LogH3 = N3.frac (473867909384233586841254649417586740717836365982311) (3267615793181839589477536947371629916960878398139997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E2LogH4 = N3.frac (72781057093395566908697780) (644919227691678685863837819) := rfl
  have hInt19 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (644919227691678685863837819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (466802256168834227068219563910232845280125485448571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124818347517054522400521 : Int) * (72781057093395566908697780 : Int) * (466802256168834227068219563910232845280125485448571 : Int) = (1009379030771337110433583643907699348244411504820 : Int) * 6514335633249279655190281 * 644919227691678685863837819 := rfl
  have hBridge23 : ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH4) = N3.frac (1009379030771337110433583643907699348244411504820) (466802256168834227068219563910232845280125485448571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (466802256168834227068219563910232845280125485448571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3267615793181839589477536947371629916960878398139997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 466802256168834227068219563910232845280125485448571 + (1009379030771337110433583643907699348244411504820 : Int) * 7) * (3267615793181839589477536947371629916960878398139997 : Int) = (473867909384233586841254649417586740717836365982311 : Int) * 7 * 466802256168834227068219563910232845280125485448571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH4)) = N3.frac (473867909384233586841254649417586740717836365982311) (3267615793181839589477536947371629916960878398139997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3267615793181839589477536947371629916960878398139997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3267615793181839589477536947371629916960878398139997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (473867909384233586841254649417586740717836365982311 : Int) * 3267615793181839589477536947371629916960878398139997 = (473867909384233586841254649417586740717836365982311 : Int) * 3267615793181839589477536947371629916960878398139997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH4)) = q11EdgeS000G001082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 3 2 q11EdgeS000G001082E2LogH4 q11EdgeS000G001082E2LogH3 q11EdgeS000G001082E2LogH4_exact hBridge32
theorem q11EdgeS000G001082E2LogH2_exact : hsum (q11EdgeS000G001082E2LogY ^ 2) 2 4 = q11EdgeS000G001082E2LogH2 := by
  have hBridge1 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt2 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge6 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge8 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E2LogH2 = N3.frac (21582083044246073073137319401516793734641269349719746749058457064837227689312) (106431729986462831122211481576048950603815047431769254537138124981687558845785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E2LogH3 = N3.frac (473867909384233586841254649417586740717836365982311) (3267615793181839589477536947371629916960878398139997) := rfl
  have hInt19 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3267615793181839589477536947371629916960878398139997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21286345997292566224442296315209790120763009486353850907427624996337511769157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124818347517054522400521 : Int) * (473867909384233586841254649417586740717836365982311 : Int) * (21286345997292566224442296315209790120763009486353850907427624996337511769157 : Int) = (59147409390701369739004617261400722775651972673179168326166413699943184031 : Int) * 6514335633249279655190281 * 3267615793181839589477536947371629916960878398139997 := rfl
  have hBridge23 : ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH3) = N3.frac (59147409390701369739004617261400722775651972673179168326166413699943184031) (21286345997292566224442296315209790120763009486353850907427624996337511769157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21286345997292566224442296315209790120763009486353850907427624996337511769157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106431729986462831122211481576048950603815047431769254537138124981687558845785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21286345997292566224442296315209790120763009486353850907427624996337511769157 + (59147409390701369739004617261400722775651972673179168326166413699943184031 : Int) * 5) * (106431729986462831122211481576048950603815047431769254537138124981687558845785 : Int) = (21582083044246073073137319401516793734641269349719746749058457064837227689312 : Int) * 5 * 21286345997292566224442296315209790120763009486353850907427624996337511769157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH3)) = N3.frac (21582083044246073073137319401516793734641269349719746749058457064837227689312) (106431729986462831122211481576048950603815047431769254537138124981687558845785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106431729986462831122211481576048950603815047431769254537138124981687558845785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106431729986462831122211481576048950603815047431769254537138124981687558845785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21582083044246073073137319401516793734641269349719746749058457064837227689312 : Int) * 106431729986462831122211481576048950603815047431769254537138124981687558845785 = (21582083044246073073137319401516793734641269349719746749058457064837227689312 : Int) * 106431729986462831122211481576048950603815047431769254537138124981687558845785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH3)) = q11EdgeS000G001082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 2 3 q11EdgeS000G001082E2LogH3 q11EdgeS000G001082E2LogH2 q11EdgeS000G001082E2LogH3_exact hBridge32
theorem q11EdgeS000G001082E2LogH1_exact : hsum (q11EdgeS000G001082E2LogY ^ 2) 1 5 = q11EdgeS000G001082E2LogH1 := by
  have hBridge1 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt2 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge6 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge8 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E2LogH1 = N3.frac (701413530983856602391057915292243727134380602946761501575453268505158294286162107283511129209554610241) (2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E2LogH2 = N3.frac (21582083044246073073137319401516793734641269349719746749058457064837227689312) (106431729986462831122211481576048950603815047431769254537138124981687558845785) := rfl
  have hInt19 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106431729986462831122211481576048950603815047431769254537138124981687558845785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (693332011159180693361814177418600953203771090821762818142570416262004199067244712903414973388909815585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124818347517054522400521 : Int) * (21582083044246073073137319401516793734641269349719746749058457064837227689312 : Int) * (693332011159180693361814177418600953203771090821762818142570416262004199067244712903414973388909815585 : Int) = (2693839941558636343081245957880924643536504041666227810960950747718031739639131460032051940214931552 : Int) * 6514335633249279655190281 * 106431729986462831122211481576048950603815047431769254537138124981687558845785 := rfl
  have hBridge23 : ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH2) = N3.frac (2693839941558636343081245957880924643536504041666227810960950747718031739639131460032051940214931552) (693332011159180693361814177418600953203771090821762818142570416262004199067244712903414973388909815585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (693332011159180693361814177418600953203771090821762818142570416262004199067244712903414973388909815585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 693332011159180693361814177418600953203771090821762818142570416262004199067244712903414973388909815585 + (2693839941558636343081245957880924643536504041666227810960950747718031739639131460032051940214931552 : Int) * 3) * (2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755 : Int) = (701413530983856602391057915292243727134380602946761501575453268505158294286162107283511129209554610241 : Int) * 3 * 693332011159180693361814177418600953203771090821762818142570416262004199067244712903414973388909815585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH2)) = N3.frac (701413530983856602391057915292243727134380602946761501575453268505158294286162107283511129209554610241) (2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (701413530983856602391057915292243727134380602946761501575453268505158294286162107283511129209554610241 : Int) * 2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755 = (701413530983856602391057915292243727134380602946761501575453268505158294286162107283511129209554610241 : Int) * 2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH2)) = q11EdgeS000G001082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 1 4 q11EdgeS000G001082E2LogH2 q11EdgeS000G001082E2LogH1 q11EdgeS000G001082E2LogH2_exact hBridge32
theorem q11EdgeS000G001082E2LogH0_exact : hsum (q11EdgeS000G001082E2LogY ^ 2) 0 6 = q11EdgeS000G001082E2LogH0 := by
  have hBridge1 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt2 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge6 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge8 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E2LogH0 = N3.frac (4545780518587807091547860316114210576849038163826320935592296400887779869397000398841884188130912543400666080991623099077774572) (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E2LogH1 = N3.frac (701413530983856602391057915292243727134380602946761501575453268505158294286162107283511129209554610241) (2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755) := rfl
  have hInt19 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124818347517054522400521 : Int) * (701413530983856602391057915292243727134380602946761501575453268505158294286162107283511129209554610241 : Int) * (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 : Int) = (29183092621169101021203036892360540551349637220136147296061595289499706439637564715528634761938840607645516480065527283445187 : Int) * 6514335633249279655190281 * 2079996033477542080085442532255802859611313272465288454427711248786012597201734138710244920166729446755 := rfl
  have hBridge23 : ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH1) = N3.frac (29183092621169101021203036892360540551349637220136147296061595289499706439637564715528634761938840607645516480065527283445187) (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 + (29183092621169101021203036892360540551349637220136147296061595289499706439637564715528634761938840607645516480065527283445187 : Int) * 1) * (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 : Int) = (4545780518587807091547860316114210576849038163826320935592296400887779869397000398841884188130912543400666080991623099077774572 : Int) * 1 * 4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH1)) = N3.frac (4545780518587807091547860316114210576849038163826320935592296400887779869397000398841884188130912543400666080991623099077774572) (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4545780518587807091547860316114210576849038163826320935592296400887779869397000398841884188130912543400666080991623099077774572 : Int) * 4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 = (4545780518587807091547860316114210576849038163826320935592296400887779869397000398841884188130912543400666080991623099077774572 : Int) * 4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082E2LogY ^ 2) * q11EdgeS000G001082E2LogH1)) = q11EdgeS000G001082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 0 5 q11EdgeS000G001082E2LogH1 q11EdgeS000G001082E2LogH0 q11EdgeS000G001082E2LogH1_exact hBridge32
theorem q11EdgeS000G001082E2LogP0_exact : (q11EdgeS000G001082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082E2LogP0 := by
  have hBridge1 : q11EdgeS000G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082E2LogP1_exact : (q11EdgeS000G001082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082E2LogP1 := by
  have hBridge1 : q11EdgeS000G001082E2LogP1 = N3.frac (124818347517054522400521) (6514335633249279655190281) := rfl
  have hBridge2 : q11EdgeS000G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt4 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge8 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge10 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124818347517054522400521 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 1 * 6514335633249279655190281 := rfl
  have hBridge15 : (q11EdgeS000G001082E2LogP0 * (q11EdgeS000G001082E2LogY ^ 2)) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124818347517054522400521 : Int) * 6514335633249279655190281 = (124818347517054522400521 : Int) * 6514335633249279655190281 := rfl
  have hBridge19 : (q11EdgeS000G001082E2LogP0 * (q11EdgeS000G001082E2LogY ^ 2)) = q11EdgeS000G001082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 0 q11EdgeS000G001082E2LogP0 q11EdgeS000G001082E2LogP1 q11EdgeS000G001082E2LogP0_exact hBridge19
theorem q11EdgeS000G001082E2LogP2_exact : (q11EdgeS000G001082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082E2LogP2 := by
  have hBridge1 : q11EdgeS000G001082E2LogP2 = N3.frac (15579619876888190857160385452404872572341071441) (42436568742621293369838142173657531389102316858961) := rfl
  have hBridge2 : q11EdgeS000G001082E2LogP1 = N3.frac (124818347517054522400521) (6514335633249279655190281) := rfl
  have hBridge3 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt4 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge8 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge10 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge9.trans hBridge8
  have hInt11 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42436568742621293369838142173657531389102316858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124818347517054522400521 : Int) * (124818347517054522400521 : Int) * (42436568742621293369838142173657531389102316858961 : Int) = (15579619876888190857160385452404872572341071441 : Int) * 6514335633249279655190281 * 6514335633249279655190281 := rfl
  have hBridge15 : (q11EdgeS000G001082E2LogP1 * (q11EdgeS000G001082E2LogY ^ 2)) = N3.frac (15579619876888190857160385452404872572341071441) (42436568742621293369838142173657531389102316858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42436568742621293369838142173657531389102316858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42436568742621293369838142173657531389102316858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15579619876888190857160385452404872572341071441 : Int) * 42436568742621293369838142173657531389102316858961 = (15579619876888190857160385452404872572341071441 : Int) * 42436568742621293369838142173657531389102316858961 := rfl
  have hBridge19 : (q11EdgeS000G001082E2LogP1 * (q11EdgeS000G001082E2LogY ^ 2)) = q11EdgeS000G001082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 1 q11EdgeS000G001082E2LogP1 q11EdgeS000G001082E2LogP2 q11EdgeS000G001082E2LogP1_exact hBridge19
theorem q11EdgeS000G001082E2LogP3_exact : (q11EdgeS000G001082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082E2LogP3 := by
  have hBridge1 : q11EdgeS000G001082E2LogP3 = N3.frac (1944622407977040401237359729856991836954940337619903109440724476620761) (276446051912890470447302549548179092477441681640959102693865259692694958041) := rfl
  have hBridge2 : q11EdgeS000G001082E2LogP2 = N3.frac (15579619876888190857160385452404872572341071441) (42436568742621293369838142173657531389102316858961) := rfl
  have hBridge3 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt4 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge8 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge10 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge9.trans hBridge8
  have hInt11 : (42436568742621293369838142173657531389102316858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (276446051912890470447302549548179092477441681640959102693865259692694958041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15579619876888190857160385452404872572341071441 : Int) * (124818347517054522400521 : Int) * (276446051912890470447302549548179092477441681640959102693865259692694958041 : Int) = (1944622407977040401237359729856991836954940337619903109440724476620761 : Int) * 42436568742621293369838142173657531389102316858961 * 6514335633249279655190281 := rfl
  have hBridge15 : (q11EdgeS000G001082E2LogP2 * (q11EdgeS000G001082E2LogY ^ 2)) = N3.frac (1944622407977040401237359729856991836954940337619903109440724476620761) (276446051912890470447302549548179092477441681640959102693865259692694958041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (276446051912890470447302549548179092477441681640959102693865259692694958041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (276446051912890470447302549548179092477441681640959102693865259692694958041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1944622407977040401237359729856991836954940337619903109440724476620761 : Int) * 276446051912890470447302549548179092477441681640959102693865259692694958041 = (1944622407977040401237359729856991836954940337619903109440724476620761 : Int) * 276446051912890470447302549548179092477441681640959102693865259692694958041 := rfl
  have hBridge19 : (q11EdgeS000G001082E2LogP2 * (q11EdgeS000G001082E2LogY ^ 2)) = q11EdgeS000G001082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 2 q11EdgeS000G001082E2LogP2 q11EdgeS000G001082E2LogP3 q11EdgeS000G001082E2LogP2_exact hBridge19
theorem q11EdgeS000G001082E2LogP4_exact : (q11EdgeS000G001082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082E2LogP4 := by
  have hBridge1 : q11EdgeS000G001082E2LogP4 = N3.frac (242724555508329607240583719226959709688453765402029059756158602556292228791223162231865816481) (1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521) := rfl
  have hBridge2 : q11EdgeS000G001082E2LogP3 = N3.frac (1944622407977040401237359729856991836954940337619903109440724476620761) (276446051912890470447302549548179092477441681640959102693865259692694958041) := rfl
  have hBridge3 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt4 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge8 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge10 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge9.trans hBridge8
  have hInt11 : (276446051912890470447302549548179092477441681640959102693865259692694958041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1944622407977040401237359729856991836954940337619903109440724476620761 : Int) * (124818347517054522400521 : Int) * (1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521 : Int) = (242724555508329607240583719226959709688453765402029059756158602556292228791223162231865816481 : Int) * 276446051912890470447302549548179092477441681640959102693865259692694958041 * 6514335633249279655190281 := rfl
  have hBridge15 : (q11EdgeS000G001082E2LogP3 * (q11EdgeS000G001082E2LogY ^ 2)) = N3.frac (242724555508329607240583719226959709688453765402029059756158602556292228791223162231865816481) (1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (242724555508329607240583719226959709688453765402029059756158602556292228791223162231865816481 : Int) * 1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521 = (242724555508329607240583719226959709688453765402029059756158602556292228791223162231865816481 : Int) * 1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521 := rfl
  have hBridge19 : (q11EdgeS000G001082E2LogP3 * (q11EdgeS000G001082E2LogY ^ 2)) = q11EdgeS000G001082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 3 q11EdgeS000G001082E2LogP3 q11EdgeS000G001082E2LogP4 q11EdgeS000G001082E2LogP3_exact hBridge19
theorem q11EdgeS000G001082E2LogP5_exact : (q11EdgeS000G001082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082E2LogP5 := by
  have hBridge1 : q11EdgeS000G001082E2LogP5 = N3.frac (30296477920361275430167004936000665366396377998130418157903403735822474290194339322303571649779101975992305764786601) (11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401) := rfl
  have hBridge2 : q11EdgeS000G001082E2LogP4 = N3.frac (242724555508329607240583719226959709688453765402029059756158602556292228791223162231865816481) (1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521) := rfl
  have hBridge3 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt4 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge8 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge10 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge9.trans hBridge8
  have hInt11 : (1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (242724555508329607240583719226959709688453765402029059756158602556292228791223162231865816481 : Int) * (124818347517054522400521 : Int) * (11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401 : Int) = (30296477920361275430167004936000665366396377998130418157903403735822474290194339322303571649779101975992305764786601 : Int) * 1800862366647222580160556304983379099230574261874708618552130951329881036538297955593285645165999521 * 6514335633249279655190281 := rfl
  have hBridge15 : (q11EdgeS000G001082E2LogP4 * (q11EdgeS000G001082E2LogY ^ 2)) = N3.frac (30296477920361275430167004936000665366396377998130418157903403735822474290194339322303571649779101975992305764786601) (11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30296477920361275430167004936000665366396377998130418157903403735822474290194339322303571649779101975992305764786601 : Int) * 11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401 = (30296477920361275430167004936000665366396377998130418157903403735822474290194339322303571649779101975992305764786601 : Int) * 11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401 := rfl
  have hBridge19 : (q11EdgeS000G001082E2LogP4 * (q11EdgeS000G001082E2LogY ^ 2)) = q11EdgeS000G001082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 4 q11EdgeS000G001082E2LogP4 q11EdgeS000G001082E2LogP5 q11EdgeS000G001082E2LogP4_exact hBridge19
theorem q11EdgeS000G001082E2LogP6_exact : (q11EdgeS000G001082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082E2LogP6 := by
  have hBridge1 : q11EdgeS000G001082E2LogP6 = N3.frac (3781556309606422963535488458048807355855128855189764466457371806463044078172388631616108676103894581765427088806367179984541709277816219121) (76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681) := rfl
  have hBridge2 : q11EdgeS000G001082E2LogP5 = N3.frac (30296477920361275430167004936000665366396377998130418157903403735822474290194339322303571649779101975992305764786601) (11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401) := rfl
  have hBridge3 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hInt4 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge8 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge10 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge9.trans hBridge8
  have hInt11 : (11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30296477920361275430167004936000665366396377998130418157903403735822474290194339322303571649779101975992305764786601 : Int) * (124818347517054522400521 : Int) * (76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681 : Int) = (3781556309606422963535488458048807355855128855189764466457371806463044078172388631616108676103894581765427088806367179984541709277816219121 : Int) * 11731421885627631144225083842134675418955035134042038411159051443112416007681461906821702736023308318942910557172876809855401 * 6514335633249279655190281 := rfl
  have hBridge15 : (q11EdgeS000G001082E2LogP5 * (q11EdgeS000G001082E2LogY ^ 2)) = N3.frac (3781556309606422963535488458048807355855128855189764466457371806463044078172388631616108676103894581765427088806367179984541709277816219121) (76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3781556309606422963535488458048807355855128855189764466457371806463044078172388631616108676103894581765427088806367179984541709277816219121 : Int) * 76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681 = (3781556309606422963535488458048807355855128855189764466457371806463044078172388631616108676103894581765427088806367179984541709277816219121 : Int) * 76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681 := rfl
  have hBridge19 : (q11EdgeS000G001082E2LogP5 * (q11EdgeS000G001082E2LogY ^ 2)) = q11EdgeS000G001082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2LogY ^ 2) 5 q11EdgeS000G001082E2LogP5 q11EdgeS000G001082E2LogP6 q11EdgeS000G001082E2LogP5_exact hBridge19
def q11EdgeS000G001082E2LogPositive : QI := ⟨((-15468834893 : Rat) / 8589934592), ((-61875339571 : Rat) / 34359738368)⟩
theorem q11EdgeS000G001082E2LogPositive_exact : logPos q11EdgeS000G001082E2LogArgument q11EdgeS000G001082E2LogK = q11EdgeS000G001082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082E2LogArgument q11EdgeS000G001082E2LogK q11EdgeS000G001082E2LogDown q11EdgeS000G001082E2LogUp q11EdgeS000G001082E2LogY q11EdgeS000G001082E2LogH0 q11EdgeS000G001082E2LogP6 q11EdgeS000G001082E2LogPositive
    q11EdgeS000G001082E2LogDown_exact q11EdgeS000G001082E2LogUp_exact q11EdgeS000G001082E2LogY_exact q11EdgeS000G001082E2LogH0_exact q11EdgeS000G001082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E2LogDown = N3.frac (1452808029565) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082E2LogUp = N3.frac (726404014783) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G001082E2LogY = N3.frac (353296401789) (2552319657341) := rfl
  have hBridge7 : q11EdgeS000G001082E2LogH0 = N3.frac (4545780518587807091547860316114210576849038163826320935592296400887779869397000398841884188130912543400666080991623099077774572) (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385) := rfl
  have hBridge8 : q11EdgeS000G001082E2LogP6 = N3.frac (3781556309606422963535488458048807355855128855189764466457371806463044078172388631616108676103894581765427088806367179984541709277816219121) (76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1452808029565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452808029564 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2552319657341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552319657340 rfl
  have hInt15 : (0 : Int) * 2552319657341 ≤ (353296401789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353296401789 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G001082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353296401789 : Int) * (4545780518587807091547860316114210576849038163826320935592296400887779869397000398841884188130912543400666080991623099077774572 : Int) * (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 : Int) = (1606007900539606677091916364165134691171011248725378686874678339941227693038668598060635566411704942864501624160240489955034800549279509308 : Int) * 2552319657341 * 4516597425966637990526657279221850036297688526606184788296234805598280162957362834126355553368973702793020564511557571794329385 := rfl
  have hBridge21 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0) = N3.frac (1606007900539606677091916364165134691171011248725378686874678339941227693038668598060635566411704942864501624160240489955034800549279509308) (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1606007900539606677091916364165134691171011248725378686874678339941227693038668598060635566411704942864501624160240489955034800549279509308 : Int) * (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 : Int) = (3212015801079213354183832728330269382342022497450757373749356679882455386077337196121271132823409885729003248320480979910069601098559018616 : Int) * 1 * 11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) = N3.frac (3212015801079213354183832728330269382342022497450757373749356679882455386077337196121271132823409885729003248320480979910069601098559018616) (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195054443853156955938813226749647967278875094260008465694560194203114593450731951209580135394631718948052076109971324020384110738923977215552570484874086575586221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353296401789 : Int) * (3781556309606422963535488458048807355855128855189764466457371806463044078172388631616108676103894581765427088806367179984541709277816219121 : Int) * (195054443853156955938813226749647967278875094260008465694560194203114593450731951209580135394631718948052076109971324020384110738923977215552570484874086575586221 : Int) = (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469 : Int) * 2552319657341 * 76422419618224532934746997883149258290855688528996301933889174777318413628339019669398929715396022558275517923341124982185092782051500133422750557681 := rfl
  have hBridge31 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) = N3.frac (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469) (195054443853156955938813226749647967278875094260008465694560194203114593450731951209580135394631718948052076109971324020384110738923977215552570484874086575586221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2552319657341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (353296401789 : Int) * (353296401789 : Int) * (6514335633249279655190281 : Int) = (124818347517054522400521 : Int) * 2552319657341 * 2552319657341 := rfl
  have hBridge36 : (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) = N3.frac (124818347517054522400521) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G001082E2LogY ^ 2) = (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogY) := pow_two q11EdgeS000G001082E2LogY
  have hBridge38 : (q11EdgeS000G001082E2LogY ^ 2) = N3.frac (124818347517054522400521) (6514335633249279655190281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6514335633249279655190281 - (124818347517054522400521 : Int) * 1) * (6514335633249279655190281 : Int) = (6389517285732225132789760 : Int) * 1 * 6514335633249279655190281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2)) = N3.frac (6389517285732225132789760) (6514335633249279655190281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195054443853156955938813226749647967278875094260008465694560194203114593450731951209580135394631718948052076109971324020384110738923977215552570484874086575586221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6514335633249279655190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191317090617418710986382987364719603550473720996698187166636361204795989370941737153758261625489138873829791214736899156437511598159693397844806569785997561692160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6389517285732225132789760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469 : Int) * 6514335633249279655190281 * (191317090617418710986382987364719603550473720996698187166636361204795989370941737153758261625489138873829791214736899156437511598159693397844806569785997561692160 : Int) = (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469 : Int) * 195054443853156955938813226749647967278875094260008465694560194203114593450731951209580135394631718948052076109971324020384110738923977215552570484874086575586221 * (6389517285732225132789760 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))) = N3.frac (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469) (191317090617418710986382987364719603550473720996698187166636361204795989370941737153758261625489138873829791214736899156437511598159693397844806569785997561692160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (191317090617418710986382987364719603550473720996698187166636361204795989370941737153758261625489138873829791214736899156437511598159693397844806569785997561692160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469 : Int) * (95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080 : Int) = (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469 : Int) * 1 * 191317090617418710986382987364719603550473720996698187166636361204795989370941737153758261625489138873829791214736899156437511598159693397844806569785997561692160 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2)))) = N3.frac (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469) (95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G001082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G001082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G001082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G001082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((726404014783 : Int) * 1099511627776 - (1452808029565 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G001082E2LogUp - q11EdgeS000G001082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1452808029565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1452808029565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1452808029565 : Int) = (1 : Int) * 1099511627776 * (1452808029565 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G001082E2LogUp - q11EdgeS000G001082E2LogDown) / q11EdgeS000G001082E2LogDown) = N3.frac (1) (1452808029565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3212015801079213354183832728330269382342022497450757373749356679882455386077337196121271132823409885729003248320480979910069601098559018616 : Int) * 95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080 - (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469 : Int) * 11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285) * (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) = (2052323048201194619447170268140786589734731059671137384026539815173748152167041008937990682481655229254061939657583515161094649058023418309879104339868229394042103 : Int) * 11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 * 95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) = N3.frac (2052323048201194619447170268140786589734731059671137384026539815173748152167041008937990682481655229254061939657583515161094649058023418309879104339868229394042103) (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G001082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2052323048201194619447170268140786589734731059671137384026539815173748152167041008937990682481655229254061939657583515161094649058023418309879104339868229394042103 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160) * (702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 : Int) = (-1264976132157465728020981388853726490326880663720260340671243470038623958073563273313557873103984892927225759354067385554295782265467008573041486210418036612265459543167382588089 : Int) * 7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) + ((q11EdgeS000G001082E2LogK : Rat) * L2.hi)) = N3.frac (-1264976132157465728020981388853726490326880663720260340671243470038623958073563273313557873103984892927225759354067385554295782265467008573041486210418036612265459543167382588089) (702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3212015801079213354183832728330269382342022497450757373749356679882455386077337196121271132823409885729003248320480979910069601098559018616 : Int) * 95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080 + (1336010237346438887780310026235183514566452305699490624781798843177128367622009338801300639237490403267098441716118883641281526530044187975073680407469 : Int) * 11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285) * (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) = (2052323048406940195998521856858954333774949320914371039104261371390145174016318777551780120657055527696635461760716675185376957138780773395505909288029576176792329 : Int) * 11527800394590412091678790711029655643763404792497844720515572646225080174018253949990388427071831399253522221860505006676296782450087265285 * 95658545308709355493191493682359801775236860498349093583318180602397994685470868576879130812744569436914895607368449578218755799079846698922403284892998780846080 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) = N3.frac (2052323048406940195998521856858954333774949320914371039104261371390145174016318777551780120657055527696635461760716675185376957138780773395505909288029576176792329) (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1452808029565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2052323048406940195998521856858954333774949320914371039104261371390145174016318777551780120657055527696635461760716675185376957138780773395505909288029576176792329 : Int) * 1452808029565 + (1 : Int) * 7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160) * (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) = (2052323048412010176229135024500444085822637098959924257658669093294795480041201864625304486954372037168237166403544942373160649967219194524620856007440279651414793 : Int) * 7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 * 1452808029565 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) + ((q11EdgeS000G001082E2LogUp - q11EdgeS000G001082E2LogDown) / q11EdgeS000G001082E2LogDown)) = N3.frac (2052323048412010176229135024500444085822637098959924257658669093294795480041201864625304486954372037168237166403544942373160649967219194524620856007440279651414793) (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G001082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2052323048412010176229135024500444085822637098959924257658669093294795480041201864625304486954372037168237166403544942373160649967219194524620856007440279651414793 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160) * (702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 : Int) = (-1264976132137360789818689720884407208061519519241518505282849210309604223834756800973310934279802327375903365367965717887670440678925080466036339777812341379414072027259114353991 : Int) * 7365707988770620372975745013541704736693238258372880205915499906384645590781256880419693072581331846642446961767370617522844196529148195817025052936760906125148160 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) + ((q11EdgeS000G001082E2LogUp - q11EdgeS000G001082E2LogDown) / q11EdgeS000G001082E2LogDown)) + ((q11EdgeS000G001082E2LogK : Rat) * L2.lo)) = N3.frac (-1264976132137360789818689720884407208061519519241518505282849210309604223834756800973310934279802327375903365367965717887670440678925080466036339777812341379414072027259114353991) (702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1980010866304 : Int) * 702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 ≤ (-1264976132157465728020981388853726490326880663720260340671243470038623958073563273313557873103984892927225759354067385554295782265467008573041486210418036612265459543167382588089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62811254103096196969698984931141467241956966095923242574806117429702120449864358209167171268937498220679786909241517792248587533638856231706464175624021935357831740903900839936 rfl
  have hInt114 : (-1264976132157465728020981388853726490326880663720260340671243470038623958073563273313557873103984892927225759354067385554295782265467008573041486210418036612265459543167382588089 : Int) * 1099511627776 < ((-1980010866304 : Int)+1) * 702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639637399000791396583438318758977774157163198620118342004232493637559154916084975021775847890506533174512069643585422508010449153177187223133724130875545680642168259096099160063 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) + ((q11EdgeS000G001082E2LogK : Rat) * L2.hi))) = N3.frac (-1980010866304) 1099511627776 := root129_rdn_cert (-1980010866304 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1980010866272 : Int)-1) * 702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 < (-1264976132137360789818689720884407208061519519241518505282849210309604223834756800973310934279802327375903365367965717887670440678925080466036339777812341379414072027259114353991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392516337020179819290807040788685730192982316261847814133621832081627294374666852427997699260480805989569970531023405034960198049136371655188073314729863355822932911228907945983 rfl
  have hInt118 : (-1264976132137360789818689720884407208061519519241518505282849210309604223834756800973310934279802327375903365367965717887670440678925080466036339777812341379414072027259114353991 : Int) * 1099511627776 ≤ (-1980010866272 : Int) * 702448653103887593553137303690119241399120164716041584579038611067261275365949333230943019159444031395191856552826940300259036686816043454840188306499567616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309932316083707774262330262901433511206137848454193770445416778985633980991282480802945319898963225405621886021803535265298838637679671799652114991769704260177067088771092054016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) + ((q11EdgeS000G001082E2LogUp - q11EdgeS000G001082E2LogDown) / q11EdgeS000G001082E2LogDown)) + ((q11EdgeS000G001082E2LogK : Rat) * L2.lo))) = N3.frac (-1980010866272) 1099511627776 := root129_rup_cert (-1980010866272 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G001082E2LogPositive.lo = N3.frac (-15468834893) (8589934592) := rfl
  have hBridge121 : q11EdgeS000G001082E2LogPositive.hi = N3.frac (-61875339571) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1980010866304 : Int) * 8589934592 = (-15468834893 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) + ((q11EdgeS000G001082E2LogK : Rat) * L2.hi))) = q11EdgeS000G001082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1980010866272 : Int) * 34359738368 = (-61875339571 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082E2LogY * q11EdgeS000G001082E2LogP6) / ((1 : Rat) - (q11EdgeS000G001082E2LogY ^ 2))))) + ((q11EdgeS000G001082E2LogUp - q11EdgeS000G001082E2LogDown) / q11EdgeS000G001082E2LogDown)) + ((q11EdgeS000G001082E2LogK : Rat) * L2.lo))) = q11EdgeS000G001082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G001082E2LogValue : QI := ⟨((-15468834893 : Rat) / 8589934592), ((-61875339571 : Rat) / 34359738368)⟩
theorem q11EdgeS000G001082E2LogValue_exact : logI q11EdgeS000G001082E2LogArgument = q11EdgeS000G001082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082E2LogArgument q11EdgeS000G001082E2LogK q11EdgeS000G001082E2LogPositive q11EdgeS000G001082E2LogValue q11EdgeS000G001082E2LogK_exact q11EdgeS000G001082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E2LogArgument = N3.frac (258071231139508777902628794718830328068401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (258071231139508777902628794718830328068401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258071231139508777902628794718830328068400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082E2LogPositive.lo = N3.frac (-15468834893) (8589934592) := rfl
  have hBridge10 : q11EdgeS000G001082E2LogPositive.hi = N3.frac (-61875339571) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G001082E2LogValue.lo = N3.frac (-15468834893) (8589934592) := rfl
  have hBridge12 : q11EdgeS000G001082E2LogValue.hi = N3.frac (-61875339571) (34359738368) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-15468834893 : Int) * 8589934592 = (-15468834893 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS000G001082E2LogPositive.lo = q11EdgeS000G001082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-61875339571 : Int) * 34359738368 = (-61875339571 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G001082E2LogPositive.hi = q11EdgeS000G001082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082E2AtanMagnitude : Rat := ((507996442445623214201 : Rat) / 3293266175000000000)
def q11EdgeS000G001082E2AtanReduced : Rat := ((3293266175000000000 : Rat) / 507996442445623214201)
def q11EdgeS000G001082E2AtanRatio : Rat := ((3293266175000000000 : Rat) / 507996442445623214201)
def q11EdgeS000G001082E2AtanDown : Rat := ((1781993017 : Rat) / 274877906944)
def q11EdgeS000G001082E2AtanUp : Rat := ((7127972069 : Rat) / 1099511627776)
def q11EdgeS000G001082E2AtanIndex : Nat := 0
theorem q11EdgeS000G001082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082E2AtanArgument = q11EdgeS000G001082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082E2AtanArgument = N3.frac (507996442445623214201) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (507996442445623214201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507996442445623214201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082E2AtanMagnitude = N3.frac (507996442445623214201) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507996442445623214201 : Int) * 3293266175000000000 = (507996442445623214201 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082E2AtanArgument = q11EdgeS000G001082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082E2AtanMagnitude = q11EdgeS000G001082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G001082E2AtanMagnitude = N3.frac (507996442445623214201) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (507996442445623214201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504703176270623214200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (507996442445623214201 : Int) = (3293266175000000000 : Int) * 1 * (507996442445623214201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082E2AtanMagnitude) = N3.frac (3293266175000000000) (507996442445623214201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082E2AtanReduced = N3.frac (3293266175000000000) (507996442445623214201) := rfl
  have hInt14 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 507996442445623214201 = (3293266175000000000 : Int) * 507996442445623214201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082E2AtanMagnitude) = q11EdgeS000G001082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082E2AtanIndex_exact : atIdx q11EdgeS000G001082E2AtanReduced = q11EdgeS000G001082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G001082E2AtanReduced = N3.frac (3293266175000000000) (507996442445623214201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (507996442445623214201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507996442445623214200 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 507996442445623214201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481650313045623214200 rfl
  have hBridge13 : q11EdgeS000G001082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082E2AtanIndex]
theorem q11EdgeS000G001082E2AtanRatio_exact : (q11EdgeS000G001082E2AtanReduced - (q11EdgeS000G001082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082E2AtanReduced * ((q11EdgeS000G001082E2AtanIndex : Rat) / 4)) = q11EdgeS000G001082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G001082E2AtanReduced = N3.frac (3293266175000000000) (507996442445623214201) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 507996442445623214201) * (507996442445623214201 : Int) = (3293266175000000000 : Int) * 507996442445623214201 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082E2AtanReduced - ((q11EdgeS000G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (507996442445623214201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 507996442445623214201 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082E2AtanReduced * ((q11EdgeS000G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082E2AtanReduced * ((q11EdgeS000G001082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (507996442445623214201 : Int) = (3293266175000000000 : Int) * 507996442445623214201 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082E2AtanReduced - ((q11EdgeS000G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082E2AtanReduced * ((q11EdgeS000G001082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (507996442445623214201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082E2AtanRatio = N3.frac (3293266175000000000) (507996442445623214201) := rfl
  have hInt35 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (507996442445623214201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 507996442445623214201 = (3293266175000000000 : Int) * 507996442445623214201 := rfl
  have hBridge38 : ((q11EdgeS000G001082E2AtanReduced - ((q11EdgeS000G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082E2AtanReduced * ((q11EdgeS000G001082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082E2AtanDown_exact : rdn q11EdgeS000G001082E2AtanRatio = q11EdgeS000G001082E2AtanDown := by
  have hBridge1 : q11EdgeS000G001082E2AtanRatio = N3.frac (3293266175000000000) (507996442445623214201) := rfl
  have hInt2 : 0 < (507996442445623214201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7127972068 : Int) * 507996442445623214201 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378119397122891062332 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((7127972068 : Int)+1) * 507996442445623214201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129877045322732151868 rfl
  have hBridge5 : (rdn q11EdgeS000G001082E2AtanRatio) = N3.frac (7127972068) 1099511627776 := root129_rdn_cert (7127972068 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7127972068 : Int) * 274877906944 = (1781993017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082E2AtanRatio) = q11EdgeS000G001082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082E2AtanUp_exact : rup q11EdgeS000G001082E2AtanRatio = q11EdgeS000G001082E2AtanUp := by
  have hBridge1 : q11EdgeS000G001082E2AtanRatio = N3.frac (3293266175000000000) (507996442445623214201) := rfl
  have hInt2 : 0 < (507996442445623214201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7127972069 : Int)-1) * 507996442445623214201 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378119397122891062331 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (7127972069 : Int) * 507996442445623214201 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129877045322732151869 rfl
  have hBridge5 : (rup q11EdgeS000G001082E2AtanRatio) = N3.frac (7127972069) 1099511627776 := root129_rup_cert (7127972069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082E2AtanUp = N3.frac (7127972069) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7127972069 : Int) * 1099511627776 = (7127972069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082E2AtanRatio) = q11EdgeS000G001082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082E2AtanH0 : Rat := ((1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819 : Rat) / (495 * 2 ^ 380))
def q11EdgeS000G001082E2AtanH1 : Rat := ((5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309 : Rat) / (495 * 2 ^ 304))
def q11EdgeS000G001082E2AtanH2 : Rat := ((42703273590800540309523450011364521741785853507264288929125976792984579 : Rat) / (495 * 2 ^ 228))
def q11EdgeS000G001082E2AtanH3 : Rat := ((565171612034289667087101622687877031249572695519 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G001082E2AtanH4 : Rat := ((831107921493043826749895 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G001082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082E2AtanP1 : Rat := ((3175499112636762289 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G001082E2AtanP2 : Rat := ((10083794614356864710954640948692519521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G001082E2AtanP3 : Rat := ((32021080849901586481184348441062733845640745639369143569 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G001082E2AtanP4 : Rat := ((101682913824532509896629502815383696807429220844982561508551475102966069441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G001082E2AtanP5 : Rat := ((322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G001082E2AtanP6 : Rat := ((1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G001082E2AtanH6_exact : hsum (-q11EdgeS000G001082E2AtanDown ^ 2) 6 0 = q11EdgeS000G001082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge8 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (-3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082E2AtanH5_exact : hsum (-q11EdgeS000G001082E2AtanDown ^ 2) 5 1 = q11EdgeS000G001082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge8 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (-3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3175499112636762289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH6)) = q11EdgeS000G001082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E2AtanDown ^ 2) 5 0 q11EdgeS000G001082E2AtanH6 q11EdgeS000G001082E2AtanH5 q11EdgeS000G001082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a2d295006c62c9a3 : q11EdgeS000G001082E2AtanH4 = N3.frac (831107921493043826749895) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanH4_exact : hsum (-q11EdgeS000G001082E2AtanDown ^ 2) 4 2 = q11EdgeS000G001082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge8 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (-3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E2AtanH4 = N3.frac (831107921493043826749895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a2d295006c62c9a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3175499112636762289 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-3175499112636762289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH5) = N3.frac (-3175499112636762289) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-3175499112636762289 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831107921493043826749895 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH5)) = N3.frac (831107921493043826749895) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831107921493043826749895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831107921493043826749895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH5)) = q11EdgeS000G001082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E2AtanDown ^ 2) 4 1 q11EdgeS000G001082E2AtanH5 q11EdgeS000G001082E2AtanH4 q11EdgeS000G001082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d984e1aaec79839a : q11EdgeS000G001082E2AtanH3 = N3.frac (565171612034289667087101622687877031249572695519) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanH3_exact : hsum (-q11EdgeS000G001082E2AtanDown ^ 2) 3 3 = q11EdgeS000G001082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge8 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (-3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E2AtanH3 = N3.frac (565171612034289667087101622687877031249572695519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d984e1aaec79839a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E2AtanH4 = N3.frac (831107921493043826749895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a2d295006c62c9a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3175499112636762289 : Int) * (831107921493043826749895 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-2639182467206544568517316303291822570709655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH4) = N3.frac (-2639182467206544568517316303291822570709655) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-2639182467206544568517316303291822570709655 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565171612034289667087101622687877031249572695519 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH4)) = N3.frac (565171612034289667087101622687877031249572695519) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565171612034289667087101622687877031249572695519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565171612034289667087101622687877031249572695519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH4)) = q11EdgeS000G001082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E2AtanDown ^ 2) 3 2 q11EdgeS000G001082E2AtanH4 q11EdgeS000G001082E2AtanH3 q11EdgeS000G001082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7792d1798289dc81 : q11EdgeS000G001082E2AtanH2 = N3.frac (42703273590800540309523450011364521741785853507264288929125976792984579) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanH2_exact : hsum (-q11EdgeS000G001082E2AtanDown ^ 2) 2 4 = q11EdgeS000G001082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge8 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (-3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E2AtanH2 = N3.frac (42703273590800540309523450011364521741785853507264288929125976792984579) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7792d1798289dc81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E2AtanH3 = N3.frac (565171612034289667087101622687877031249572695519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d984e1aaec79839a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3175499112636762289 : Int) * (565171612034289667087101622687877031249572695519 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-256385993214625045820377294914649051076651607995576188428368354713 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH3) = N3.frac (-256385993214625045820377294914649051076651607995576188428368354713) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-256385993214625045820377294914649051076651607995576188428368354713 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42703273590800540309523450011364521741785853507264288929125976792984579 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH3)) = N3.frac (42703273590800540309523450011364521741785853507264288929125976792984579) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42703273590800540309523450011364521741785853507264288929125976792984579 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42703273590800540309523450011364521741785853507264288929125976792984579 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH3)) = q11EdgeS000G001082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E2AtanDown ^ 2) 2 3 q11EdgeS000G001082E2AtanH3 q11EdgeS000G001082E2AtanH2 q11EdgeS000G001082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c7b4f4e88c1065f : q11EdgeS000G001082E2AtanH1 = N3.frac (5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanH1_exact : hsum (-q11EdgeS000G001082E2AtanDown ^ 2) 1 5 = q11EdgeS000G001082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge8 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (-3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E2AtanH1 = N3.frac (5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6c7b4f4e88c1065f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E2AtanH2 = N3.frac (42703273590800540309523450011364521741785853507264288929125976792984579) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7792d1798289dc81
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3175499112636762289 : Int) * (42703273590800540309523450011364521741785853507264288929125976792984579 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-135604207394272001361483322044193349227759219984169662070855256988722754196255587665741331 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH2) = N3.frac (-135604207394272001361483322044193349227759219984169662070855256988722754196255587665741331) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-135604207394272001361483322044193349227759219984169662070855256988722754196255587665741331 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH2)) = N3.frac (5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH2)) = q11EdgeS000G001082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E2AtanDown ^ 2) 1 4 q11EdgeS000G001082E2AtanH2 q11EdgeS000G001082E2AtanH1 q11EdgeS000G001082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eca14f062bc6a0c7 : q11EdgeS000G001082E2AtanH0 = N3.frac (1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanH0_exact : hsum (-q11EdgeS000G001082E2AtanDown ^ 2) 0 6 = q11EdgeS000G001082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge8 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (-3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E2AtanH0 = N3.frac (1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eca14f062bc6a0c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E2AtanH1 = N3.frac (5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6c7b4f4e88c1065f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3175499112636762289 : Int) * (5377639373315648995747335134078714151826648800058087532017339931038577908621012648736503331309 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-17076689058044357838468352668685982112853440372014152927463425669464867548748069827001883098264180116708444206301 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH1) = N3.frac (-17076689058044357838468352668685982112853440372014152927463425669464867548748069827001883098264180116708444206301) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-17076689058044357838468352668685982112853440372014152927463425669464867548748069827001883098264180116708444206301 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH1)) = N3.frac (1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082E2AtanDown ^ 2)) * q11EdgeS000G001082E2AtanH1)) = q11EdgeS000G001082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E2AtanDown ^ 2) 0 5 q11EdgeS000G001082E2AtanH1 q11EdgeS000G001082E2AtanH0 q11EdgeS000G001082E2AtanH1_exact hBridge33
theorem q11EdgeS000G001082E2AtanP0_exact : (q11EdgeS000G001082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7b7812885287d69 : q11EdgeS000G001082E2AtanP1 = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanP1_exact : (q11EdgeS000G001082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G001082E2AtanP1 = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a7b7812885287d69
  have hBridge2 : q11EdgeS000G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge10 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3175499112636762289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E2AtanP0 * (q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3175499112636762289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (3175499112636762289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E2AtanP0 * (q11EdgeS000G001082E2AtanDown ^ 2)) = q11EdgeS000G001082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2AtanDown ^ 2) 0 q11EdgeS000G001082E2AtanP0 q11EdgeS000G001082E2AtanP1 q11EdgeS000G001082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_727ce4965a681494 : q11EdgeS000G001082E2AtanP2 = N3.frac (10083794614356864710954640948692519521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanP2_exact : (q11EdgeS000G001082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G001082E2AtanP2 = N3.frac (10083794614356864710954640948692519521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_727ce4965a681494
  have hBridge2 : q11EdgeS000G001082E2AtanP1 = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a7b7812885287d69
  have hBridge3 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge10 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3175499112636762289 : Int) * (3175499112636762289 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (10083794614356864710954640948692519521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E2AtanP1 * (q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (10083794614356864710954640948692519521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10083794614356864710954640948692519521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (10083794614356864710954640948692519521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E2AtanP1 * (q11EdgeS000G001082E2AtanDown ^ 2)) = q11EdgeS000G001082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2AtanDown ^ 2) 1 q11EdgeS000G001082E2AtanP1 q11EdgeS000G001082E2AtanP2 q11EdgeS000G001082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51978a0a7e7f0320 : q11EdgeS000G001082E2AtanP3 = N3.frac (32021080849901586481184348441062733845640745639369143569) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanP3_exact : (q11EdgeS000G001082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G001082E2AtanP3 = N3.frac (32021080849901586481184348441062733845640745639369143569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_51978a0a7e7f0320
  have hBridge2 : q11EdgeS000G001082E2AtanP2 = N3.frac (10083794614356864710954640948692519521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_727ce4965a681494
  have hBridge3 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge10 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10083794614356864710954640948692519521 : Int) * (3175499112636762289 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (32021080849901586481184348441062733845640745639369143569 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E2AtanP2 * (q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (32021080849901586481184348441062733845640745639369143569) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32021080849901586481184348441062733845640745639369143569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (32021080849901586481184348441062733845640745639369143569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E2AtanP2 * (q11EdgeS000G001082E2AtanDown ^ 2)) = q11EdgeS000G001082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2AtanDown ^ 2) 2 q11EdgeS000G001082E2AtanP2 q11EdgeS000G001082E2AtanP3 q11EdgeS000G001082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a0d4972b372f1635 : q11EdgeS000G001082E2AtanP4 = N3.frac (101682913824532509896629502815383696807429220844982561508551475102966069441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanP4_exact : (q11EdgeS000G001082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G001082E2AtanP4 = N3.frac (101682913824532509896629502815383696807429220844982561508551475102966069441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a0d4972b372f1635
  have hBridge2 : q11EdgeS000G001082E2AtanP3 = N3.frac (32021080849901586481184348441062733845640745639369143569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_51978a0a7e7f0320
  have hBridge3 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge10 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32021080849901586481184348441062733845640745639369143569 : Int) * (3175499112636762289 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (101682913824532509896629502815383696807429220844982561508551475102966069441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E2AtanP3 * (q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (101682913824532509896629502815383696807429220844982561508551475102966069441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101682913824532509896629502815383696807429220844982561508551475102966069441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (101682913824532509896629502815383696807429220844982561508551475102966069441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E2AtanP3 * (q11EdgeS000G001082E2AtanDown ^ 2)) = q11EdgeS000G001082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2AtanDown ^ 2) 3 q11EdgeS000G001082E2AtanP3 q11EdgeS000G001082E2AtanP4 q11EdgeS000G001082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_39d0b4883c4622c4 : q11EdgeS000G001082E2AtanP5 = N3.frac (322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanP5_exact : (q11EdgeS000G001082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G001082E2AtanP5 = N3.frac (322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_39d0b4883c4622c4
  have hBridge2 : q11EdgeS000G001082E2AtanP4 = N3.frac (101682913824532509896629502815383696807429220844982561508551475102966069441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a0d4972b372f1635
  have hBridge3 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge10 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101682913824532509896629502815383696807429220844982561508551475102966069441 : Int) * (3175499112636762289 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E2AtanP4 * (q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E2AtanP4 * (q11EdgeS000G001082E2AtanDown ^ 2)) = q11EdgeS000G001082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2AtanDown ^ 2) 4 q11EdgeS000G001082E2AtanP4 q11EdgeS000G001082E2AtanP5 q11EdgeS000G001082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_494fc4305377d421 : q11EdgeS000G001082E2AtanP6 = N3.frac (1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanP6_exact : (q11EdgeS000G001082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G001082E2AtanP6 = N3.frac (1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_494fc4305377d421
  have hBridge2 : q11EdgeS000G001082E2AtanP5 = N3.frac (322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_39d0b4883c4622c4
  have hBridge3 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1781993017 : Int) * (1781993017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3175499112636762289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E2AtanDown ^ 2) = (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanDown) := pow_two q11EdgeS000G001082E2AtanDown
  have hBridge10 : (q11EdgeS000G001082E2AtanDown ^ 2) = N3.frac (3175499112636762289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322894002620123353950977263339945384748924392988474636596628199627027392436917021458584110449 : Int) * (3175499112636762289 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E2AtanP5 * (q11EdgeS000G001082E2AtanDown ^ 2)) = N3.frac (1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E2AtanP5 * (q11EdgeS000G001082E2AtanDown ^ 2)) = q11EdgeS000G001082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E2AtanDown ^ 2) 5 q11EdgeS000G001082E2AtanP5 q11EdgeS000G001082E2AtanP6 q11EdgeS000G001082E2AtanP5_exact hBridge19
def q11EdgeS000G001082E2AtanSeries : QI := ⟨((2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Rat) / (6435 * 2 ^ 494)), ((2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G001082E2AtanShifted : QI := ⟨((2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Rat) / (6435 * 2 ^ 494)), ((2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G001082E2AtanPositive : QI := ⟨((9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509 : Rat) / (122737884521484375 * 2 ^ 494)), ((9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS000G001082E2AtanValue : QI := ⟨((1719980953963 : Rat) / 1099511627776), ((1719980953965 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7b9b97021b03094b : q11EdgeS000G001082E2AtanSeries.lo = N3.frac (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f3ce9535c94d333 : q11EdgeS000G001082E2AtanSeries.hi = N3.frac (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanSeries_exact : atser q11EdgeS000G001082E2AtanRatio = q11EdgeS000G001082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082E2AtanRatio q11EdgeS000G001082E2AtanDown q11EdgeS000G001082E2AtanUp q11EdgeS000G001082E2AtanH0 q11EdgeS000G001082E2AtanP6 q11EdgeS000G001082E2AtanSeries
    q11EdgeS000G001082E2AtanDown_exact q11EdgeS000G001082E2AtanUp_exact q11EdgeS000G001082E2AtanH0_exact q11EdgeS000G001082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E2AtanDown = N3.frac (1781993017) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G001082E2AtanUp = N3.frac (7127972069) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082E2AtanH0 = N3.frac (1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eca14f062bc6a0c7
  have hBridge7 : q11EdgeS000G001082E2AtanP6 = N3.frac (1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_494fc4305377d421
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1781993017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1781993017 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (1781993017 : Int) * (1218982490011896156272044334745524366112541580239652742136722863768182552438146205220801860377403813457338345005910819 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (2172218285046471197405923756830934892415900532109206372992541802499143615226012862128517858333142580170147558206869903182750923 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanH0) = N3.frac (2172218285046471197405923756830934892415900532109206372992541802499143615226012862128517858333142580170147558206869903182750923) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1781993017 : Int) * (1025349618795934108014551735592368199390007161217751021514392210327496357959560426333251358195139558156534057761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1827165860677966528474054927210830489805856420870025536783263683802793792976869048115396835209504415975409083852776654937 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanP6) = N3.frac (1827165860677966528474054927210830489805856420870025536783263683802793792976869048115396835209504415975409083852776654937) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1827165860677966528474054927210830489805856420870025536783263683802793792976869048115396835209504415975409083852776654937 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1827165860677966528474054927210830489805856420870025536783263683802793792976869048115396835209504415975409083852776654937 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanP6) / (13 : Rat)) = N3.frac (1827165860677966528474054927210830489805856420870025536783263683802793792976869048115396835209504415975409083852776654937) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((2172218285046471197405923756830934892415900532109206372992541802499143615226012862128517858333142580170147558206869903182750923 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1827165860677966528474054927210830489805856420870025536783263683802793792976869048115396835209504415975409083852776654937 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanH0) - ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanP6) / (13 : Rat))) = N3.frac (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((2172218285046471197405923756830934892415900532109206372992541802499143615226012862128517858333142580170147558206869903182750923 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1827165860677966528474054927210830489805856420870025536783263683802793792976869048115396835209504415975409083852776654937 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2133666251138247618977961251823506581986799839309546850667554441084722746478674065020974055476151460522413368444328250978771289318374102245607502406679 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanH0) + ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanP6) / (13 : Rat))) = N3.frac (2133666251138247618977961251823506581986799839309546850667554441084722746478674065020974055476151460522413368444328250978771289318374102245607502406679) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7127972069 : Int) * 274877906944 - (1781993017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G001082E2AtanUp - q11EdgeS000G001082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2133666251138247618977961251823506581986799839309546850667554441084722746478674065020974055476151460522413368444328250978771289318374102245607502406679 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanH0) + ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G001082E2AtanUp - q11EdgeS000G001082E2AtanDown)) = N3.frac (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082E2AtanSeries.lo = N3.frac (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7b9b97021b03094b
  have hBridge52 : q11EdgeS000G001082E2AtanSeries.hi = N3.frac (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f3ce9535c94d333
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanH0) - ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanP6) / (13 : Rat))) = q11EdgeS000G001082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanH0) + ((q11EdgeS000G001082E2AtanDown * q11EdgeS000G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G001082E2AtanUp - q11EdgeS000G001082E2AtanDown)) = q11EdgeS000G001082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c96e88294ec30599 : q11EdgeS000G001082E2AtanShifted.lo = N3.frac (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d2bf33b92e598c1 : q11EdgeS000G001082E2AtanShifted.hi = N3.frac (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanShifted_exact : atanS q11EdgeS000G001082E2AtanReduced = q11EdgeS000G001082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082E2AtanReduced q11EdgeS000G001082E2AtanRatio q11EdgeS000G001082E2AtanIndex q11EdgeS000G001082E2AtanSeries q11EdgeS000G001082E2AtanShifted
    q11EdgeS000G001082E2AtanIndex_exact q11EdgeS000G001082E2AtanRatio_exact q11EdgeS000G001082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E2AtanSeries.lo = N3.frac (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7b9b97021b03094b
  have hBridge5 : q11EdgeS000G001082E2AtanSeries.hi = N3.frac (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f3ce9535c94d333
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082E2AtanSeries.lo) = N3.frac (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082E2AtanSeries.hi) = N3.frac (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082E2AtanShifted.lo = N3.frac (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c96e88294ec30599
  have hBridge17 : q11EdgeS000G001082E2AtanShifted.hi = N3.frac (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d2bf33b92e598c1
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082E2AtanSeries.lo) = q11EdgeS000G001082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082E2AtanSeries.hi) = q11EdgeS000G001082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0708e1bc0a0f9f9d : q11EdgeS000G001082E2AtanPositive.lo = N3.frac (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_448d5f829a48af37 : q11EdgeS000G001082E2AtanPositive.hi = N3.frac (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E2AtanPositive_exact : atanP q11EdgeS000G001082E2AtanMagnitude = q11EdgeS000G001082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082E2AtanMagnitude q11EdgeS000G001082E2AtanReduced q11EdgeS000G001082E2AtanShifted q11EdgeS000G001082E2AtanPositive
    q11EdgeS000G001082E2AtanReduced_exact q11EdgeS000G001082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E2AtanMagnitude = N3.frac (507996442445623214201) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (507996442445623214201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504703176270623214200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082E2AtanShifted.lo = N3.frac (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c96e88294ec30599
  have hBridge24 : q11EdgeS000G001082E2AtanShifted.hi = N3.frac (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d2bf33b92e598c1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (2133666251437588879191863993627340099027395626737750508653019511031051670109228549437595856218809982848369755284872687877095952038520992580336162333719 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082E2AtanShifted.hi) = N3.frac (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (2133666251138247618977961250014612379915612976120232472728832256176924889817348783605543008511385605475313010810085384121361917502719109231358614019049 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082E2AtanShifted.lo) = N3.frac (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082E2AtanPositive.lo = N3.frac (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0708e1bc0a0f9f9d
  have hBridge46 : q11EdgeS000G001082E2AtanPositive.hi = N3.frac (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_448d5f829a48af37
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082E2AtanShifted.hi) = q11EdgeS000G001082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082E2AtanShifted.lo) = q11EdgeS000G001082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082E2AtanValue_exact : atanI q11EdgeS000G001082E2AtanArgument = q11EdgeS000G001082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082E2AtanArgument q11EdgeS000G001082E2AtanMagnitude q11EdgeS000G001082E2AtanPositive q11EdgeS000G001082E2AtanValue
    q11EdgeS000G001082E2AtanMagnitude_exact q11EdgeS000G001082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E2AtanArgument = N3.frac (507996442445623214201) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (507996442445623214201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507996442445623214201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082E2AtanPositive.lo = N3.frac (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0708e1bc0a0f9f9d
  have hBridge10 : q11EdgeS000G001082E2AtanPositive.hi = N3.frac (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_448d5f829a48af37
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1719980953963 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6064173174964949162672565530457171728252877961610093161861544949665330058970480784322794003302088970514062214398803411990115527889000245848514299487340711185150377984 rfl
  have hInt13 : (9820199323720630981319790704314578269419076395824157908601474358600559421677167165957945437661786021613678702695493526966799717634237815201071633571413726867728965509 : Int) * 1099511627776 < ((1719980953963 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 213468050436116465121365148830023639713443615905247261819290998831315922062391642387884050827151915240152254903150218738699385703568540384603601312659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS000G001082E2AtanPositive.lo) = N3.frac (1719980953963) 1099511627776 := root129_rdn_cert (1719980953963 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1719980953965 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6064173209476646812280071401380648798746696156971451859303946410855893580819641907774630346027479506129348604430443204181575621884743588005415068129460923726810841087 rfl
  have hInt17 : (9820199323726340462785312492434929386878262850875743689288126554692598685980703940110982654072600415359114431384619408667523114553039947157606057495354010679265648763 : Int) * 1099511627776 ≤ (1719980953965 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 213468015924418815513859277906546569219625420543888564376889537640752400213230518936047708101761379624865864871510426547239291707825198227702832670539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS000G001082E2AtanPositive.hi) = N3.frac (1719980953965) 1099511627776 := root129_rup_cert (1719980953965 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082E2AtanValue.lo = N3.frac (1719980953963) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082E2AtanValue.hi = N3.frac (1719980953965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719980953963 : Int) * 1099511627776 = (1719980953963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082E2AtanPositive.lo) = q11EdgeS000G001082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719980953965 : Int) * 1099511627776 = (1719980953965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082E2AtanPositive.hi) = q11EdgeS000G001082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082E2 : EV := ⟨⟨((-844641184645 : Rat) / 1099511627776), ((-422320592319 : Rat) / 549755813888)⟩, ⟨((-15468834893 : Rat) / 17179869184), ((-61875339571 : Rat) / 68719476736)⟩, ⟨((1719980953963 : Rat) / 1099511627776), ((1719980953965 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082E2AtU_exact : edge q11EdgeS000G001082E2U q11EdgeS000G001082Y = q11EdgeS000G001082E2 := by
  refine q11Edge082_exact q11EdgeS000G001082E2U q11EdgeS000G001082Y q11EdgeS000G001082E2LogArgument q11EdgeS000G001082E2AtanArgument q11EdgeS000G001082E2LogValue q11EdgeS000G001082E2AtanValue q11EdgeS000G001082E2
    q11EdgeS000G001082E2LogArgument_exact q11EdgeS000G001082E2AtanArgument_exact q11EdgeS000G001082E2LogValue_exact q11EdgeS000G001082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E2U = N3.frac (507996442445623214201) (1250001654522545245000) := rfl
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
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (507996442445623214201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507996442445623214201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082E2LogValue.lo = N3.frac (-15468834893) (8589934592) := rfl
  have hBridge25 : q11EdgeS000G001082E2LogValue.hi = N3.frac (-61875339571) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-15468834893 : Int) * (17179869184 : Int) = (-15468834893 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.lo) = N3.frac (-15468834893) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-61875339571 : Int) * (68719476736 : Int) = (-61875339571 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.hi) = N3.frac (-61875339571) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082E2AtanValue.lo = N3.frac (1719980953963) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082E2AtanValue.hi = N3.frac (1719980953965) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-15468834893 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-32648704077 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.lo) - (1 : Rat)) = N3.frac (-32648704077) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21474864904480889287821230080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (507996442445623214201 : Int) * (-32648704077 : Int) * (21474864904480889287821230080000 : Int) = (-16585425521575914484290032997477 : Int) * 1250001654522545245000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS000G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.lo) - (1 : Rat))) = N3.frac (-16585425521575914484290032997477) (21474864904480889287821230080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1719980953963 : Int) * (4294972980896177857564246016 : Int) = (17701109679158062817265625 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082E2AtanValue.lo) = N3.frac (17701109679158062817265625) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21474864904480889287821230080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21474864904480889287821230080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16585425521575914484290032997477 : Int) * 4294972980896177857564246016 + (17701109679158062817265625 : Int) * 21474864904480889287821230080000) * (21474864904480889287821230080000 : Int) = (-16496919973180124170203704872477 : Int) * 21474864904480889287821230080000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E2AtanValue.lo)) = N3.frac (-16496919973180124170203704872477) (21474864904480889287821230080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-61875339571 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-130594816307 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.hi) - (1 : Rat)) = N3.frac (-130594816307) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85899459617923557151284920320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (507996442445623214201 : Int) * (-130594816307 : Int) * (85899459617923557151284920320000 : Int) = (-66341702085795661494714508775707 : Int) * 1250001654522545245000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.hi) - (1 : Rat))) = N3.frac (-66341702085795661494714508775707) (85899459617923557151284920320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1719980953965 : Int) * (4294972980896177857564246016 : Int) = (17701109679178645730859375 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082E2AtanValue.hi) = N3.frac (17701109679178645730859375) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85899459617923557151284920320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85899459617923557151284920320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66341702085795661494714508775707 : Int) * 4294972980896177857564246016 + (17701109679178645730859375 : Int) * 85899459617923557151284920320000) * (85899459617923557151284920320000 : Int) = (-65987679892212088580097321275707 : Int) * 85899459617923557151284920320000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E2AtanValue.hi)) = N3.frac (-65987679892212088580097321275707) (85899459617923557151284920320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21474864904480889287821230080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-844641184645 : Int) * 21474864904480889287821230080000 ≤ (-16496919973180124170203704872477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10388507197937323909219350478848 rfl
  have hInt80 : (-16496919973180124170203704872477 : Int) * 1099511627776 < ((-844641184645 : Int)+1) * 21474864904480889287821230080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11086357706543565378601879601151 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E2AtanValue.lo))) = N3.frac (-844641184645) 1099511627776 := root129_rdn_cert (-844641184645 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85899459617923557151284920320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-844641184638 : Int)-1) * 85899459617923557151284920320000 < (-65987679892212088580097321275707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85157889478608967751682509242367 rfl
  have hInt84 : (-65987679892212088580097321275707 : Int) * 1099511627776 ≤ (-844641184638 : Int) * 85899459617923557151284920320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741570139314589399602411077632 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E2AtanValue.hi))) = N3.frac (-844641184638) 1099511627776 := root129_rup_cert (-844641184638 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082E2.g.lo = N3.frac (-844641184645) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-844641184645 : Int) * 1099511627776 = (-844641184645 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E2AtanValue.lo))) = q11EdgeS000G001082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082E2.g.hi = N3.frac (-422320592319) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-844641184638 : Int) * 549755813888 = (-422320592319 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E2AtanValue.hi))) = q11EdgeS000G001082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082E2.l.lo = N3.frac (-15468834893) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-15468834893 : Int) * 17179869184 = (-15468834893 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.lo) = q11EdgeS000G001082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082E2.l.hi = N3.frac (-61875339571) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-61875339571 : Int) * 68719476736 = (-61875339571 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E2LogValue.hi) = q11EdgeS000G001082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082E2.a.lo = N3.frac (1719980953963) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719980953963 : Int) * 1099511627776 = (1719980953963 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082E2AtanValue.lo = q11EdgeS000G001082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082E2.a.hi = N3.frac (1719980953965) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719980953965 : Int) * 1099511627776 = (1719980953965 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082E2AtanValue.hi = q11EdgeS000G001082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082E2_exact : edge (q11EdgeS000G001082X - 2) q11EdgeS000G001082Y = q11EdgeS000G001082E2 := by
  rw [q11EdgeS000G001082E2U_exact]
  exact q11EdgeS000G001082E2AtU_exact

end Li2Lean.P0.Q11Data
end
