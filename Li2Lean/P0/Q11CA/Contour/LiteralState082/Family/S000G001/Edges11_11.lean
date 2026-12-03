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
def q11EdgeS000G001082F02U : Rat := ((6133003887797076816701 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082F02LogArgument : Rat := ((37613747533336158598895595485296199552523401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082F02AtanArgument : Rat := ((6133003887797076816701 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082F02U_exact : q11EdgeS000G001082X + frequencyEdge 2 = q11EdgeS000G001082F02U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 2 + (5 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (6133003887797076816701 : Int) * 1250001654522545245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G001082X + frequencyEdge 2) = N3.frac (6133003887797076816701) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082F02U = N3.frac (6133003887797076816701) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6133003887797076816701 : Int) * 1250001654522545245000 = (6133003887797076816701 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X + frequencyEdge 2) = q11EdgeS000G001082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082F02LogArgument_exact : q11EdgeS000G001082F02U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082F02LogArgument := by
  have hBridge1 : q11EdgeS000G001082F02U = N3.frac (6133003887797076816701) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6133003887797076816701 : Int) * (6133003887797076816701 : Int) * (1562504136309100557352723993072110025000000 : Int) = (37613736687734059199764970485296199552523401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082F02U * q11EdgeS000G001082F02U) = N3.frac (37613736687734059199764970485296199552523401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02U ^ 2) = (q11EdgeS000G001082F02U * q11EdgeS000G001082F02U) := pow_two q11EdgeS000G001082F02U
  have hBridge8 : (q11EdgeS000G001082F02U ^ 2) = N3.frac (37613736687734059199764970485296199552523401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37613736687734059199764970485296199552523401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (37613747533336158598895595485296199552523401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082F02U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (37613747533336158598895595485296199552523401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082F02LogArgument = N3.frac (37613747533336158598895595485296199552523401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37613747533336158598895595485296199552523401 : Int) * 1562504136309100557352723993072110025000000 = (37613747533336158598895595485296199552523401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082F02U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082F02AtanArgument_exact : q11EdgeS000G001082F02U / q11EdgeS000G001082Y = q11EdgeS000G001082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G001082F02U = N3.frac (6133003887797076816701) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6133003887797076816701 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (6133003887797076816701 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082F02U / q11EdgeS000G001082Y) = N3.frac (6133003887797076816701) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082F02AtanArgument = N3.frac (6133003887797076816701) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6133003887797076816701 : Int) * 3293266175000000000 = (6133003887797076816701 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082F02U / q11EdgeS000G001082Y) = q11EdgeS000G001082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082F02LogK : Int := 5
def q11EdgeS000G001082F02LogDown : Rat := ((827132865925 : Rat) / 1099511627776)
def q11EdgeS000G001082F02LogUp : Rat := ((413566432963 : Rat) / 549755813888)
def q11EdgeS000G001082F02LogY : Rat := ((-272378761851 : Rat) / 1926644493701)
theorem q11EdgeS000G001082F02LogK_exact : logRed q11EdgeS000G001082F02LogArgument = q11EdgeS000G001082F02LogK := by
  have hBridge1 : q11EdgeS000G001082F02LogArgument = N3.frac (37613747533336158598895595485296199552523401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (290855799580915360524052474670523266036601 : Int) * 37613747533336158598895595485296199552523401 + (-7001694497837120337815354211123424567585583 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082F02LogArgument.num = (37613747533336158598895595485296199552523401 : Int) ∧ q11EdgeS000G001082F02LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (290855799580915360524052474670523266036601) (-7001694497837120337815354211123424567585583) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37613747533336158598895595485296199552523401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37613747533336158598895595485296199552523401 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37613747533336158598895595485296199552523401 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37613747533336158598895595485296199552523401 : Int) * 1 * (25000066180945608917643583889153760400000000 : Int) = (37613747533336158598895595485296199552523401 : Int) * 1562504136309100557352723993072110025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082F02LogArgument / pow2z (4 : Int)) = N3.frac (37613747533336158598895595485296199552523401) (25000066180945608917643583889153760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25000066180945608917643583889153760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000066180945608917643583889153760399999999 rfl
  have hInt41 : (4 : Int) * 25000066180945608917643583889153760400000000 < (37613747533336158598895595485296199552523401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12840977876226040126112450899273557057570202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G001082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G001082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37613747533336158598895595485296199552523401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G001082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G001082F02LogDown_exact : rdn (q11EdgeS000G001082F02LogArgument / pow2z q11EdgeS000G001082F02LogK) = q11EdgeS000G001082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogArgument = N3.frac (37613747533336158598895595485296199552523401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000132361891217835287167778307520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37613747533336158598895595485296199552523401 : Int) * 1 * (50000132361891217835287167778307520800000000 : Int) = (37613747533336158598895595485296199552523401 : Int) * 1562504136309100557352723993072110025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F02LogArgument / pow2z q11EdgeS000G001082F02LogK) = N3.frac (37613747533336158598895595485296199552523401) (50000132361891217835287167778307520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000132361891217835287167778307520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827132865925 : Int) * 50000132361891217835287167778307520800000000 ≤ (37613747533336158598895595485296199552523401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13522303681045988067046318215978701841586176 rfl
  have hInt18 : (37613747533336158598895595485296199552523401 : Int) * 1099511627776 < ((827132865925 : Int)+1) * 50000132361891217835287167778307520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36477828680845229768240849562328818958413823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082F02LogArgument / pow2z q11EdgeS000G001082F02LogK)) = N3.frac (827132865925) 1099511627776 := root129_rdn_cert (827132865925 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F02LogDown = N3.frac (827132865925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827132865925 : Int) * 1099511627776 = (827132865925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082F02LogArgument / pow2z q11EdgeS000G001082F02LogK)) = q11EdgeS000G001082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F02LogUp_exact : rup (q11EdgeS000G001082F02LogArgument / pow2z q11EdgeS000G001082F02LogK) = q11EdgeS000G001082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogArgument = N3.frac (37613747533336158598895595485296199552523401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000132361891217835287167778307520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37613747533336158598895595485296199552523401 : Int) * 1 * (50000132361891217835287167778307520800000000 : Int) = (37613747533336158598895595485296199552523401 : Int) * 1562504136309100557352723993072110025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F02LogArgument / pow2z q11EdgeS000G001082F02LogK) = N3.frac (37613747533336158598895595485296199552523401) (50000132361891217835287167778307520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000132361891217835287167778307520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827132865926 : Int)-1) * 50000132361891217835287167778307520800000000 < (37613747533336158598895595485296199552523401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13522303681045988067046318215978701841586175 rfl
  have hInt18 : (37613747533336158598895595485296199552523401 : Int) * 1099511627776 ≤ (827132865926 : Int) * 50000132361891217835287167778307520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36477828680845229768240849562328818958413824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082F02LogArgument / pow2z q11EdgeS000G001082F02LogK)) = N3.frac (827132865926) 1099511627776 := root129_rup_cert (827132865926 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F02LogUp = N3.frac (413566432963) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827132865926 : Int) * 549755813888 = (413566432963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082F02LogArgument / pow2z q11EdgeS000G001082F02LogK)) = q11EdgeS000G001082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F02LogY_exact : logCoordinate q11EdgeS000G001082F02LogDown = q11EdgeS000G001082F02LogY := by
  have hBridge1 : q11EdgeS000G001082F02LogDown = N3.frac (827132865925) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((827132865925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272378761851 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082F02LogDown - (1 : Rat)) = N3.frac (-272378761851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((827132865925 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926644493701 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082F02LogDown + (1 : Rat)) = N3.frac (1926644493701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272378761851 : Int) * 1099511627776 * (1926644493701 : Int) = (-272378761851 : Int) * 1099511627776 * (1926644493701 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082F02LogDown - (1 : Rat)) / (q11EdgeS000G001082F02LogDown + (1 : Rat))) = N3.frac (-272378761851) (1926644493701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082F02LogDown = ((q11EdgeS000G001082F02LogDown - (1 : Rat)) / (q11EdgeS000G001082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082F02LogDown = N3.frac (-272378761851) (1926644493701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt23 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272378761851 : Int) * 1926644493701 = (-272378761851 : Int) * 1926644493701 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082F02LogDown = q11EdgeS000G001082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082F02LogH0 : Rat := ((39020901836506895531326796979467454956555128407293884890894379601253403149708876333973246795129941270952522855391941048592116 : Rat) / 38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055)
def q11EdgeS000G001082F02LogH1 : Rat := ((10568834912070778183372869702120799220834316499062719059155961778474092299059792155502550646732086583 : Rat) / 31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165)
def q11EdgeS000G001082F02LogH2 : Rat := ((570761985662710921946345365095487979479909939648968955107273963824585794976 : Rat) / 2813016005127198044839534711132890145502365516246245103603216846328727171055)
def q11EdgeS000G001082F02LogH3 : Rat := ((153959688018370186457985693425957779164779883564871 : Rat) / 1060955253481601460599620584973009570694166664839677)
def q11EdgeS000G001082F02LogH4 : Rat := ((41499260765359562871967220 : Rat) / 367483941505729880239062699)
def q11EdgeS000G001082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F02LogP1 : Rat := ((74190189907483772946201 : Rat) / 3711959005108382628677401)
def q11EdgeS000G001082F02LogP2 : Rat := ((5504184278508507082150276204650089995640332401 : Rat) / 13778639655605213774021046558091033385638528114801)
def q11EdgeS000G001082F02LogP3 : Rat := ((408356476908332694584630727532667286318946541352285995558174730158601 : Rat) / 51145745547767237178900631111507093554588463931749910974603942660522312201)
def q11EdgeS000G001082F02LogP4 : Rat := ((30296044571780214657904988890582059443241099415681334987514156171472619008138881573770424801 : Rat) / 189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601)
def q11EdgeS000G001082F02LogP5 : Rat := ((2247669300225967025275923092423503135671152910555475836919653219219084204944749338034979787142976633436979089131001 : Rat) / 704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001)
def q11EdgeS000G001082F02LogP6 : Rat := ((166755012232985653217396459364488419655024429268907532660844633011527846249855912313638913696730500035574646405399551573617040730614277201 : Rat) / 2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401)
theorem q11EdgeS000G001082F02LogH6_exact : hsum (q11EdgeS000G001082F02LogY ^ 2) 6 0 = q11EdgeS000G001082F02LogH6 := by
  have hBridge1 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt2 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge6 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge8 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082F02LogH5_exact : hsum (q11EdgeS000G001082F02LogY ^ 2) 5 1 = q11EdgeS000G001082F02LogH5 := by
  have hBridge1 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt2 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge6 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge8 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74190189907483772946201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711959005108382628677401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH6)) = q11EdgeS000G001082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 5 0 q11EdgeS000G001082F02LogH6 q11EdgeS000G001082F02LogH5 q11EdgeS000G001082F02LogH6_exact hBridge32
theorem q11EdgeS000G001082F02LogH4_exact : hsum (q11EdgeS000G001082F02LogY ^ 2) 4 2 = q11EdgeS000G001082F02LogH4 := by
  have hBridge1 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt2 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge6 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge8 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogH4 = N3.frac (41499260765359562871967220) (367483941505729880239062699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40831549056192208915451411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74190189907483772946201 : Int) * (1 : Int) * (40831549056192208915451411 : Int) = (74190189907483772946201 : Int) * 3711959005108382628677401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH5) = N3.frac (74190189907483772946201) (40831549056192208915451411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40831549056192208915451411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367483941505729880239062699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40831549056192208915451411 + (74190189907483772946201 : Int) * 9) * (367483941505729880239062699 : Int) = (41499260765359562871967220 : Int) * 9 * 40831549056192208915451411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH5)) = N3.frac (41499260765359562871967220) (367483941505729880239062699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367483941505729880239062699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367483941505729880239062699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41499260765359562871967220 : Int) * 367483941505729880239062699 = (41499260765359562871967220 : Int) * 367483941505729880239062699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH5)) = q11EdgeS000G001082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 4 1 q11EdgeS000G001082F02LogH5 q11EdgeS000G001082F02LogH4 q11EdgeS000G001082F02LogH5_exact hBridge32
theorem q11EdgeS000G001082F02LogH3_exact : hsum (q11EdgeS000G001082F02LogY ^ 2) 3 3 = q11EdgeS000G001082F02LogH3 := by
  have hBridge1 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt2 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge6 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge8 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogH3 = N3.frac (153959688018370186457985693425957779164779883564871) (1060955253481601460599620584973009570694166664839677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F02LogH4 = N3.frac (41499260765359562871967220) (367483941505729880239062699) := rfl
  have hInt19 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367483941505729880239062699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151565036211657351514231512139001367242023809262811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74190189907483772946201 : Int) * (41499260765359562871967220 : Int) * (151565036211657351514231512139001367242023809262811 : Int) = (342093115244690706250597326708058846108010614580 : Int) * 3711959005108382628677401 * 367483941505729880239062699 := rfl
  have hBridge23 : ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH4) = N3.frac (342093115244690706250597326708058846108010614580) (151565036211657351514231512139001367242023809262811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151565036211657351514231512139001367242023809262811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1060955253481601460599620584973009570694166664839677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151565036211657351514231512139001367242023809262811 + (342093115244690706250597326708058846108010614580 : Int) * 7) * (1060955253481601460599620584973009570694166664839677 : Int) = (153959688018370186457985693425957779164779883564871 : Int) * 7 * 151565036211657351514231512139001367242023809262811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH4)) = N3.frac (153959688018370186457985693425957779164779883564871) (1060955253481601460599620584973009570694166664839677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1060955253481601460599620584973009570694166664839677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1060955253481601460599620584973009570694166664839677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153959688018370186457985693425957779164779883564871 : Int) * 1060955253481601460599620584973009570694166664839677 = (153959688018370186457985693425957779164779883564871 : Int) * 1060955253481601460599620584973009570694166664839677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH4)) = q11EdgeS000G001082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 3 2 q11EdgeS000G001082F02LogH4 q11EdgeS000G001082F02LogH3 q11EdgeS000G001082F02LogH4_exact hBridge32
theorem q11EdgeS000G001082F02LogH2_exact : hsum (q11EdgeS000G001082F02LogY ^ 2) 2 4 = q11EdgeS000G001082F02LogH2 := by
  have hBridge1 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt2 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge6 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge8 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogH2 = N3.frac (570761985662710921946345365095487979479909939648968955107273963824585794976) (2813016005127198044839534711132890145502365516246245103603216846328727171055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F02LogH3 = N3.frac (153959688018370186457985693425957779164779883564871) (1060955253481601460599620584973009570694166664839677) := rfl
  have hInt19 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1060955253481601460599620584973009570694166664839677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (562603201025439608967906942226578029100473103249249020720643369265745434211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74190189907483772946201 : Int) * (153959688018370186457985693425957779164779883564871 : Int) * (562603201025439608967906942226578029100473103249249020720643369265745434211 : Int) = (1631756927454262595687684573781990075887367279943986877326118911768072153 : Int) * 3711959005108382628677401 * 1060955253481601460599620584973009570694166664839677 := rfl
  have hBridge23 : ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH3) = N3.frac (1631756927454262595687684573781990075887367279943986877326118911768072153) (562603201025439608967906942226578029100473103249249020720643369265745434211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (562603201025439608967906942226578029100473103249249020720643369265745434211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2813016005127198044839534711132890145502365516246245103603216846328727171055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 562603201025439608967906942226578029100473103249249020720643369265745434211 + (1631756927454262595687684573781990075887367279943986877326118911768072153 : Int) * 5) * (2813016005127198044839534711132890145502365516246245103603216846328727171055 : Int) = (570761985662710921946345365095487979479909939648968955107273963824585794976 : Int) * 5 * 562603201025439608967906942226578029100473103249249020720643369265745434211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH3)) = N3.frac (570761985662710921946345365095487979479909939648968955107273963824585794976) (2813016005127198044839534711132890145502365516246245103603216846328727171055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2813016005127198044839534711132890145502365516246245103603216846328727171055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2813016005127198044839534711132890145502365516246245103603216846328727171055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (570761985662710921946345365095487979479909939648968955107273963824585794976 : Int) * 2813016005127198044839534711132890145502365516246245103603216846328727171055 = (570761985662710921946345365095487979479909939648968955107273963824585794976 : Int) * 2813016005127198044839534711132890145502365516246245103603216846328727171055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH3)) = q11EdgeS000G001082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 2 3 q11EdgeS000G001082F02LogH3 q11EdgeS000G001082F02LogH2 q11EdgeS000G001082F02LogH3_exact hBridge32
theorem q11EdgeS000G001082F02LogH1_exact : hsum (q11EdgeS000G001082F02LogY ^ 2) 1 5 = q11EdgeS000G001082F02LogH1 := by
  have hBridge1 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt2 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge6 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge8 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogH1 = N3.frac (10568834912070778183372869702120799220834316499062719059155961778474092299059792155502550646732086583) (31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F02LogH2 = N3.frac (570761985662710921946345365095487979479909939648968955107273963824585794976) (2813016005127198044839534711132890145502365516246245103603216846328727171055) := rfl
  have hInt19 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2813016005127198044839534711132890145502365516246245103603216846328727171055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10441800091745911022107791704265145020335415070892702982077911362228991603270684897888872546939828055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74190189907483772946201 : Int) * (570761985662710921946345365095487979479909939648968955107273963824585794976 : Int) * (10441800091745911022107791704265145020335415070892702982077911362228991603270684897888872546939828055 : Int) = (42344940108289053755025999285218066832967142723338692359350138748366898596369085871226033264086176 : Int) * 3711959005108382628677401 * 2813016005127198044839534711132890145502365516246245103603216846328727171055 := rfl
  have hBridge23 : ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH2) = N3.frac (42344940108289053755025999285218066832967142723338692359350138748366898596369085871226033264086176) (10441800091745911022107791704265145020335415070892702982077911362228991603270684897888872546939828055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10441800091745911022107791704265145020335415070892702982077911362228991603270684897888872546939828055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10441800091745911022107791704265145020335415070892702982077911362228991603270684897888872546939828055 + (42344940108289053755025999285218066832967142723338692359350138748366898596369085871226033264086176 : Int) * 3) * (31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165 : Int) = (10568834912070778183372869702120799220834316499062719059155961778474092299059792155502550646732086583 : Int) * 3 * 10441800091745911022107791704265145020335415070892702982077911362228991603270684897888872546939828055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH2)) = N3.frac (10568834912070778183372869702120799220834316499062719059155961778474092299059792155502550646732086583) (31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10568834912070778183372869702120799220834316499062719059155961778474092299059792155502550646732086583 : Int) * 31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165 = (10568834912070778183372869702120799220834316499062719059155961778474092299059792155502550646732086583 : Int) * 31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH2)) = q11EdgeS000G001082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 1 4 q11EdgeS000G001082F02LogH2 q11EdgeS000G001082F02LogH1 q11EdgeS000G001082F02LogH2_exact hBridge32
theorem q11EdgeS000G001082F02LogH0_exact : hsum (q11EdgeS000G001082F02LogY ^ 2) 0 6 = q11EdgeS000G001082F02LogH0 := by
  have hBridge1 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt2 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge6 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge8 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F02LogH0 = N3.frac (39020901836506895531326796979467454956555128407293884890894379601253403149708876333973246795129941270952522855391941048592116) (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F02LogH1 = N3.frac (10568834912070778183372869702120799220834316499062719059155961778474092299059792155502550646732086583) (31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165) := rfl
  have hInt19 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74190189907483772946201 : Int) * (10568834912070778183372869702120799220834316499062719059155961778474092299059792155502550646732086583 : Int) * (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 : Int) = (261367956409125198817676713377172554218480880115023439005534948976852068926872792299449489579088449934425505753326044307061 : Int) * 3711959005108382628677401 * 31325400275237733066323375112795435061006245212678108946233734086686974809812054693666617640819484165 := rfl
  have hBridge23 : ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH1) = N3.frac (261367956409125198817676713377172554218480880115023439005534948976852068926872792299449489579088449934425505753326044307061) (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 + (261367956409125198817676713377172554218480880115023439005534948976852068926872792299449489579088449934425505753326044307061 : Int) * 1) * (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 : Int) = (39020901836506895531326796979467454956555128407293884890894379601253403149708876333973246795129941270952522855391941048592116 : Int) * 1 * 38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH1)) = N3.frac (39020901836506895531326796979467454956555128407293884890894379601253403149708876333973246795129941270952522855391941048592116) (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39020901836506895531326796979467454956555128407293884890894379601253403149708876333973246795129941270952522855391941048592116 : Int) * 38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 = (39020901836506895531326796979467454956555128407293884890894379601253403149708876333973246795129941270952522855391941048592116 : Int) * 38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F02LogY ^ 2) * q11EdgeS000G001082F02LogH1)) = q11EdgeS000G001082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 0 5 q11EdgeS000G001082F02LogH1 q11EdgeS000G001082F02LogH0 q11EdgeS000G001082F02LogH1_exact hBridge32
theorem q11EdgeS000G001082F02LogP0_exact : (q11EdgeS000G001082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F02LogP0 := by
  have hBridge1 : q11EdgeS000G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082F02LogP1_exact : (q11EdgeS000G001082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F02LogP1 := by
  have hBridge1 : q11EdgeS000G001082F02LogP1 = N3.frac (74190189907483772946201) (3711959005108382628677401) := rfl
  have hBridge2 : q11EdgeS000G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt4 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge8 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge10 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74190189907483772946201 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1 * 3711959005108382628677401 := rfl
  have hBridge15 : (q11EdgeS000G001082F02LogP0 * (q11EdgeS000G001082F02LogY ^ 2)) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74190189907483772946201 : Int) * 3711959005108382628677401 = (74190189907483772946201 : Int) * 3711959005108382628677401 := rfl
  have hBridge19 : (q11EdgeS000G001082F02LogP0 * (q11EdgeS000G001082F02LogY ^ 2)) = q11EdgeS000G001082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 0 q11EdgeS000G001082F02LogP0 q11EdgeS000G001082F02LogP1 q11EdgeS000G001082F02LogP0_exact hBridge19
theorem q11EdgeS000G001082F02LogP2_exact : (q11EdgeS000G001082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F02LogP2 := by
  have hBridge1 : q11EdgeS000G001082F02LogP2 = N3.frac (5504184278508507082150276204650089995640332401) (13778639655605213774021046558091033385638528114801) := rfl
  have hBridge2 : q11EdgeS000G001082F02LogP1 = N3.frac (74190189907483772946201) (3711959005108382628677401) := rfl
  have hBridge3 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt4 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge8 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge10 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge9.trans hBridge8
  have hInt11 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13778639655605213774021046558091033385638528114801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74190189907483772946201 : Int) * (74190189907483772946201 : Int) * (13778639655605213774021046558091033385638528114801 : Int) = (5504184278508507082150276204650089995640332401 : Int) * 3711959005108382628677401 * 3711959005108382628677401 := rfl
  have hBridge15 : (q11EdgeS000G001082F02LogP1 * (q11EdgeS000G001082F02LogY ^ 2)) = N3.frac (5504184278508507082150276204650089995640332401) (13778639655605213774021046558091033385638528114801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13778639655605213774021046558091033385638528114801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13778639655605213774021046558091033385638528114801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5504184278508507082150276204650089995640332401 : Int) * 13778639655605213774021046558091033385638528114801 = (5504184278508507082150276204650089995640332401 : Int) * 13778639655605213774021046558091033385638528114801 := rfl
  have hBridge19 : (q11EdgeS000G001082F02LogP1 * (q11EdgeS000G001082F02LogY ^ 2)) = q11EdgeS000G001082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 1 q11EdgeS000G001082F02LogP1 q11EdgeS000G001082F02LogP2 q11EdgeS000G001082F02LogP1_exact hBridge19
theorem q11EdgeS000G001082F02LogP3_exact : (q11EdgeS000G001082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F02LogP3 := by
  have hBridge1 : q11EdgeS000G001082F02LogP3 = N3.frac (408356476908332694584630727532667286318946541352285995558174730158601) (51145745547767237178900631111507093554588463931749910974603942660522312201) := rfl
  have hBridge2 : q11EdgeS000G001082F02LogP2 = N3.frac (5504184278508507082150276204650089995640332401) (13778639655605213774021046558091033385638528114801) := rfl
  have hBridge3 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt4 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge8 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge10 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge9.trans hBridge8
  have hInt11 : (13778639655605213774021046558091033385638528114801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51145745547767237178900631111507093554588463931749910974603942660522312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5504184278508507082150276204650089995640332401 : Int) * (74190189907483772946201 : Int) * (51145745547767237178900631111507093554588463931749910974603942660522312201 : Int) = (408356476908332694584630727532667286318946541352285995558174730158601 : Int) * 13778639655605213774021046558091033385638528114801 * 3711959005108382628677401 := rfl
  have hBridge15 : (q11EdgeS000G001082F02LogP2 * (q11EdgeS000G001082F02LogY ^ 2)) = N3.frac (408356476908332694584630727532667286318946541352285995558174730158601) (51145745547767237178900631111507093554588463931749910974603942660522312201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51145745547767237178900631111507093554588463931749910974603942660522312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51145745547767237178900631111507093554588463931749910974603942660522312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408356476908332694584630727532667286318946541352285995558174730158601 : Int) * 51145745547767237178900631111507093554588463931749910974603942660522312201 = (408356476908332694584630727532667286318946541352285995558174730158601 : Int) * 51145745547767237178900631111507093554588463931749910974603942660522312201 := rfl
  have hBridge19 : (q11EdgeS000G001082F02LogP2 * (q11EdgeS000G001082F02LogY ^ 2)) = q11EdgeS000G001082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 2 q11EdgeS000G001082F02LogP2 q11EdgeS000G001082F02LogP3 q11EdgeS000G001082F02LogP2_exact hBridge19
theorem q11EdgeS000G001082F02LogP4_exact : (q11EdgeS000G001082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F02LogP4 := by
  have hBridge1 : q11EdgeS000G001082F02LogP4 = N3.frac (30296044571780214657904988890582059443241099415681334987514156171472619008138881573770424801) (189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601) := rfl
  have hBridge2 : q11EdgeS000G001082F02LogP3 = N3.frac (408356476908332694584630727532667286318946541352285995558174730158601) (51145745547767237178900631111507093554588463931749910974603942660522312201) := rfl
  have hBridge3 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt4 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge8 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge10 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge9.trans hBridge8
  have hInt11 : (51145745547767237178900631111507093554588463931749910974603942660522312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (408356476908332694584630727532667286318946541352285995558174730158601 : Int) * (74190189907483772946201 : Int) * (189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601 : Int) = (30296044571780214657904988890582059443241099415681334987514156171472619008138881573770424801 : Int) * 51145745547767237178900631111507093554588463931749910974603942660522312201 * 3711959005108382628677401 := rfl
  have hBridge15 : (q11EdgeS000G001082F02LogP3 * (q11EdgeS000G001082F02LogY ^ 2)) = N3.frac (30296044571780214657904988890582059443241099415681334987514156171472619008138881573770424801) (189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30296044571780214657904988890582059443241099415681334987514156171472619008138881573770424801 : Int) * 189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601 = (30296044571780214657904988890582059443241099415681334987514156171472619008138881573770424801 : Int) * 189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601 := rfl
  have hBridge19 : (q11EdgeS000G001082F02LogP3 * (q11EdgeS000G001082F02LogY ^ 2)) = q11EdgeS000G001082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 3 q11EdgeS000G001082F02LogP3 q11EdgeS000G001082F02LogP4 q11EdgeS000G001082F02LogP3_exact hBridge19
theorem q11EdgeS000G001082F02LogP5_exact : (q11EdgeS000G001082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F02LogP5 := by
  have hBridge1 : q11EdgeS000G001082F02LogP5 = N3.frac (2247669300225967025275923092423503135671152910555475836919653219219084204944749338034979787142976633436979089131001) (704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001) := rfl
  have hBridge2 : q11EdgeS000G001082F02LogP4 = N3.frac (30296044571780214657904988890582059443241099415681334987514156171472619008138881573770424801) (189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601) := rfl
  have hBridge3 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt4 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge8 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge10 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge9.trans hBridge8
  have hInt11 : (189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30296044571780214657904988890582059443241099415681334987514156171472619008138881573770424801 : Int) * (74190189907483772946201 : Int) * (704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001 : Int) = (2247669300225967025275923092423503135671152910555475836919653219219084204944749338034979787142976633436979089131001 : Int) * 189850910759016564038323485532093545824280274016230963310507479313254392786739725416161319035269601 * 3711959005108382628677401 := rfl
  have hBridge15 : (q11EdgeS000G001082F02LogP4 * (q11EdgeS000G001082F02LogY ^ 2)) = N3.frac (2247669300225967025275923092423503135671152910555475836919653219219084204944749338034979787142976633436979089131001) (704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2247669300225967025275923092423503135671152910555475836919653219219084204944749338034979787142976633436979089131001 : Int) * 704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001 = (2247669300225967025275923092423503135671152910555475836919653219219084204944749338034979787142976633436979089131001 : Int) * 704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001 := rfl
  have hBridge19 : (q11EdgeS000G001082F02LogP4 * (q11EdgeS000G001082F02LogY ^ 2)) = q11EdgeS000G001082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 4 q11EdgeS000G001082F02LogP4 q11EdgeS000G001082F02LogP5 q11EdgeS000G001082F02LogP4_exact hBridge19
theorem q11EdgeS000G001082F02LogP6_exact : (q11EdgeS000G001082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F02LogP6 := by
  have hBridge1 : q11EdgeS000G001082F02LogP6 = N3.frac (166755012232985653217396459364488419655024429268907532660844633011527846249855912313638913696730500035574646405399551573617040730614277201) (2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401) := rfl
  have hBridge2 : q11EdgeS000G001082F02LogP5 = N3.frac (2247669300225967025275923092423503135671152910555475836919653219219084204944749338034979787142976633436979089131001) (704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001) := rfl
  have hBridge3 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hInt4 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge8 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge10 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge9.trans hBridge8
  have hInt11 : (704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2247669300225967025275923092423503135671152910555475836919653219219084204944749338034979787142976633436979089131001 : Int) * (74190189907483772946201 : Int) * (2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401 : Int) = (166755012232985653217396459364488419655024429268907532660844633011527846249855912313638913696730500035574646405399551573617040730614277201 : Int) * 704718797819959460591074913928914225497029955039615662761615357314119110559672791666796314646379142200329042720702090987001 * 3711959005108382628677401 := rfl
  have hBridge15 : (q11EdgeS000G001082F02LogP5 * (q11EdgeS000G001082F02LogY ^ 2)) = N3.frac (166755012232985653217396459364488419655024429268907532660844633011527846249855912313638913696730500035574646405399551573617040730614277201) (2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166755012232985653217396459364488419655024429268907532660844633011527846249855912313638913696730500035574646405399551573617040730614277201 : Int) * 2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401 = (166755012232985653217396459364488419655024429268907532660844633011527846249855912313638913696730500035574646405399551573617040730614277201 : Int) * 2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401 := rfl
  have hBridge19 : (q11EdgeS000G001082F02LogP5 * (q11EdgeS000G001082F02LogY ^ 2)) = q11EdgeS000G001082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02LogY ^ 2) 5 q11EdgeS000G001082F02LogP5 q11EdgeS000G001082F02LogP6 q11EdgeS000G001082F02LogP5_exact hBridge19
def q11EdgeS000G001082F02LogPositive : QI := ⟨((3497634294489 : Rat) / 1099511627776), ((874408573633 : Rat) / 274877906944)⟩
theorem q11EdgeS000G001082F02LogPositive_exact : logPos q11EdgeS000G001082F02LogArgument q11EdgeS000G001082F02LogK = q11EdgeS000G001082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082F02LogArgument q11EdgeS000G001082F02LogK q11EdgeS000G001082F02LogDown q11EdgeS000G001082F02LogUp q11EdgeS000G001082F02LogY q11EdgeS000G001082F02LogH0 q11EdgeS000G001082F02LogP6 q11EdgeS000G001082F02LogPositive
    q11EdgeS000G001082F02LogDown_exact q11EdgeS000G001082F02LogUp_exact q11EdgeS000G001082F02LogY_exact q11EdgeS000G001082F02LogH0_exact q11EdgeS000G001082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F02LogDown = N3.frac (827132865925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082F02LogUp = N3.frac (413566432963) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G001082F02LogY = N3.frac (-272378761851) (1926644493701) := rfl
  have hBridge7 : q11EdgeS000G001082F02LogH0 = N3.frac (39020901836506895531326796979467454956555128407293884890894379601253403149708876333973246795129941270952522855391941048592116) (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055) := rfl
  have hBridge8 : q11EdgeS000G001082F02LogP6 = N3.frac (166755012232985653217396459364488419655024429268907532660844633011527846249855912313638913696730500035574646405399551573617040730614277201) (2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (827132865925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827132865924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926644493701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926644493700 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272378761851 : Int) * 1 < (0 : Int) * 1926644493701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272378761850 rfl
  have hBridge16 : q11EdgeS000G001082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082F02LogY) = N3.frac (272378761851) (1926644493701) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272378761851) (1926644493701))
  have hInt18 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272378761851 : Int) * (39020901836506895531326796979467454956555128407293884890894379601253403149708876333973246795129941270952522855391941048592116 : Int) * (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 : Int) = (-10628464928537160235646597744524992050416598871803026004065527339804193037617847326952108929415947260040393486756436022139103182800166716 : Int) * 1926644493701 * 38759533880097770332509120266090282402336647527178861451888844652276551080782003541673797305550852821018097349638615004285055 := rfl
  have hBridge22 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0) = N3.frac (-10628464928537160235646597744524992050416598871803026004065527339804193037617847326952108929415947260040393486756436022139103182800166716) (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10628464928537160235646597744524992050416598871803026004065527339804193037617847326952108929415947260040393486756436022139103182800166716 : Int) * (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 : Int) = (-21256929857074320471293195489049984100833197743606052008131054679608386075235694653904217858831894520080786973512872044278206365600333432 : Int) * 1 * 74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) = N3.frac (-21256929857074320471293195489049984100833197743606052008131054679608386075235694653904217858831894520080786973512872044278206365600333432) (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5039884838868177859213487192946023480046929954300446765458980841352010827473731582975859592128974410251980578055099772627121191159983368561105673625012932238101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272378761851 : Int) * (166755012232985653217396459364488419655024429268907532660844633011527846249855912313638913696730500035574646405399551573617040730614277201 : Int) * (5039884838868177859213487192946023480046929954300446765458980841352010827473731582975859592128974410251980578055099772627121191159983368561105673625012932238101 : Int) = (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051 : Int) * 1926644493701 * 2615887287636952164262088244942394580286645209080359629114850272142293345605812264248475027245617241204655856543969067981966756388317599355313464401 := rfl
  have hBridge32 : ((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) = N3.frac (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051) (5039884838868177859213487192946023480046929954300446765458980841352010827473731582975859592128974410251980578055099772627121191159983368561105673625012932238101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926644493701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272378761851 : Int) * (-272378761851 : Int) * (3711959005108382628677401 : Int) = (74190189907483772946201 : Int) * 1926644493701 * 1926644493701 := rfl
  have hBridge37 : (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) = N3.frac (74190189907483772946201) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082F02LogY ^ 2) = (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogY) := pow_two q11EdgeS000G001082F02LogY
  have hBridge39 : (q11EdgeS000G001082F02LogY ^ 2) = N3.frac (74190189907483772946201) (3711959005108382628677401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711959005108382628677401 - (74190189907483772946201 : Int) * 1) * (3711959005108382628677401 : Int) = (3637768815200898855731200 : Int) * 1 * 3711959005108382628677401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2)) = N3.frac (3637768815200898855731200) (3711959005108382628677401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5039884838868177859213487192946023480046929954300446765458980841352010827473731582975859592128974410251980578055099772627121191159983368561105673625012932238101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711959005108382628677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4939153658164698926235160026042667627816579876058087124256672156406245642311483040978470807709058603872283392697795027287284463146508393803408377245106123571200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637768815200898855731200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051 : Int) * 3711959005108382628677401 * (4939153658164698926235160026042667627816579876058087124256672156406245642311483040978470807709058603872283392697795027287284463146508393803408377245106123571200 : Int) = (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051 : Int) * 5039884838868177859213487192946023480046929954300446765458980841352010827473731582975859592128974410251980578055099772627121191159983368561105673625012932238101 * (3637768815200898855731200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))) = N3.frac (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051) (4939153658164698926235160026042667627816579876058087124256672156406245642311483040978470807709058603872283392697795027287284463146508393803408377245106123571200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4939153658164698926235160026042667627816579876058087124256672156406245642311483040978470807709058603872283392697795027287284463146508393803408377245106123571200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051 : Int) * (2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600 : Int) = (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051 : Int) * 1 * 4939153658164698926235160026042667627816579876058087124256672156406245642311483040978470807709058603872283392697795027287284463146508393803408377245106123571200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2)))) = N3.frac (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051) (2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G001082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G001082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G001082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((413566432963 : Int) * 1099511627776 - (827132865925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G001082F02LogUp - q11EdgeS000G001082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827132865925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (827132865925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (827132865925 : Int) = (1 : Int) * 1099511627776 * (827132865925 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082F02LogUp - q11EdgeS000G001082F02LogDown) / q11EdgeS000G001082F02LogDown) = N3.frac (1) (827132865925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21256929857074320471293195489049984100833197743606052008131054679608386075235694653904217858831894520080786973512872044278206365600333432 : Int) * 2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600 - (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051 : Int) * 74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555) * (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) = (-7732779654597412064652269002192741184481167856064036111315207623270043059162522555832531770128156592119481235756321550785216539984796181711289480664786872997401 : Int) * 74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 * 2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) = N3.frac (-7732779654597412064652269002192741184481167856064036111315207623270043059162522555832531770128156592119481235756321550785216539984796181711289480664786872997401) (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7732779654597412064652269002192741184481167856064036111315207623270043059162522555832531770128156592119481235756321550785216539984796181711289480664786872997401 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600) * (103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 : Int) = (329647568662283379843405257717098800159893875800830942045377826897545605425331857949724937887042742801749982595915242140859711824229306916877920582331949182693151625717613519 : Int) * 27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) + ((q11EdgeS000G001082F02LogK : Rat) * L2.lo)) = N3.frac (329647568662283379843405257717098800159893875800830942045377826897545605425331857949724937887042742801749982595915242140859711824229306916877920582331949182693151625717613519) (103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21256929857074320471293195489049984100833197743606052008131054679608386075235694653904217858831894520080786973512872044278206365600333432 : Int) * 2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600 + (45420523764468990964400902135490590063663246595422958877568204647558436171344446983140992093008098906517933641189857658572428231839353254671677859051 : Int) * 74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555) * (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) = (-7732779653598160541833951200975921337500374874663444686215902527963542556916236960062953936499054766073303059812927010679039671496202760610823709062009960098279 : Int) * 74675842528507724762656012436026430537806000254359211158844008875215197154067707564700502063851120830259179739552819380249641735955938555 * 2469576829082349463117580013021333813908289938029043562128336078203122821155741520489235403854529301936141696348897513643642231573254196901704188622553061785600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) = N3.frac (-7732779653598160541833951200975921337500374874663444686215902527963542556916236960062953936499054766073303059812927010679039671496202760610823709062009960098279) (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827132865925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7732779653598160541833951200975921337500374874663444686215902527963542556916236960062953936499054766073303059812927010679039671496202760610823709062009960098279 : Int) * 827132865925 + (1 : Int) * 27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600) * (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) = (-7732779653565317758964325690520730099304099386781051858036954381443110605117495659148889237377382526928443302472366878154478759429359399374687012906801205176807 : Int) * 27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 * 827132865925 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) + ((q11EdgeS000G001082F02LogUp - q11EdgeS000G001082F02LogDown) / q11EdgeS000G001082F02LogDown)) = N3.frac (-7732779653565317758964325690520730099304099386781051858036954381443110605117495659148889237377382526928443302472366878154478759429359399374687012906801205176807) (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7732779653565317758964325690520730099304099386781051858036954381443110605117495659148889237377382526928443302472366878154478759429359399374687012906801205176807 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600) * (103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 : Int) = (329647568666220507169698325791407349299483320419052826250407158823580646662064666562490495320798006507262776634672390060465827447148870765705293287770618954460530357919153201 : Int) * 27165345119905844094293380143234671952991189318319479183411696860234351032713156725381589442399822321297558659837872650080064547305796165918746074848083679641600 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) + ((q11EdgeS000G001082F02LogUp - q11EdgeS000G001082F02LogDown) / q11EdgeS000G001082F02LogDown)) + ((q11EdgeS000G001082F02LogK : Rat) * L2.hi)) = N3.frac (329647568666220507169698325791407349299483320419052826250407158823580646662064666562490495320798006507262776634672390060465827447148870765705293287770618954460530357919153201) (103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497634294489 : Int) * 103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 ≤ (329647568662283379843405257717098800159893875800830942045377826897545605425331857949724937887042742801749982595915242140859711824229306916877920582331949182693151625717613519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57552410424893501922850584418851128091422554240519698461798755421996984682635434701753559662168855174684037786762357490120103983760031943030882578783701920353944389753503744 rfl
  have hInt115 : (329647568662283379843405257717098800159893875800830942045377826897545605425331857949724937887042742801749982595915242140859711824229306916877920582331949182693151625717613519 : Int) * 1099511627776 < ((3497634294489 : Int)+1) * 103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46075157323770759301107927480084845850346814191790326499335952449380391998551839183521668618470115472355599434909214813957290682170892151812966888867984479646055610246496255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) + ((q11EdgeS000G001082F02LogK : Rat) * L2.lo))) = N3.frac (3497634294489) 1099511627776 := root129_rdn_cert (3497634294489 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497634294532 : Int)-1) * 103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 < (329647568666220507169698325791407349299483320419052826250407158823580646662064666562490495320798006507262776634672390060465827447148870765705293287770618954460530357919153201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34111840274856492924763674806414719066055853101083121914734448639521725878900438576461257131837766346720215517888494039623388954809372141893973829489871379952028239030910975 rfl
  have hInt119 : (329647568666220507169698325791407349299483320419052826250407158823580646662064666562490495320798006507262776634672390060465827447148870765705293287770618954460530357919153201 : Int) * 1099511627776 ≤ (3497634294532 : Int) * 103627567748664261223958511898935973941769368432310024961134707871377376681187273885275228280638970647039637221671572304077394665930924094843849467651686400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69515727473807768299194837092521254875713515331226903046400259231855650802286835308813971148801204300319421703783078264454005711121551952949875638161815020047971760969089024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) + ((q11EdgeS000G001082F02LogUp - q11EdgeS000G001082F02LogDown) / q11EdgeS000G001082F02LogDown)) + ((q11EdgeS000G001082F02LogK : Rat) * L2.hi))) = N3.frac (3497634294532) 1099511627776 := root129_rup_cert (3497634294532 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082F02LogPositive.lo = N3.frac (3497634294489) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G001082F02LogPositive.hi = N3.frac (874408573633) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497634294489 : Int) * 1099511627776 = (3497634294489 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) + ((q11EdgeS000G001082F02LogK : Rat) * L2.lo))) = q11EdgeS000G001082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497634294532 : Int) * 274877906944 = (874408573633 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082F02LogY * q11EdgeS000G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F02LogY) * q11EdgeS000G001082F02LogP6) / ((1 : Rat) - (q11EdgeS000G001082F02LogY ^ 2))))) + ((q11EdgeS000G001082F02LogUp - q11EdgeS000G001082F02LogDown) / q11EdgeS000G001082F02LogDown)) + ((q11EdgeS000G001082F02LogK : Rat) * L2.hi))) = q11EdgeS000G001082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082F02LogValue : QI := ⟨((3497634294489 : Rat) / 1099511627776), ((874408573633 : Rat) / 274877906944)⟩
theorem q11EdgeS000G001082F02LogValue_exact : logI q11EdgeS000G001082F02LogArgument = q11EdgeS000G001082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082F02LogArgument q11EdgeS000G001082F02LogK q11EdgeS000G001082F02LogPositive q11EdgeS000G001082F02LogValue q11EdgeS000G001082F02LogK_exact q11EdgeS000G001082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F02LogArgument = N3.frac (37613747533336158598895595485296199552523401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (37613747533336158598895595485296199552523401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37613747533336158598895595485296199552523400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F02LogPositive.lo = N3.frac (3497634294489) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082F02LogPositive.hi = N3.frac (874408573633) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G001082F02LogValue.lo = N3.frac (3497634294489) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082F02LogValue.hi = N3.frac (874408573633) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497634294489 : Int) * 1099511627776 = (3497634294489 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082F02LogPositive.lo = q11EdgeS000G001082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (874408573633 : Int) * 274877906944 = (874408573633 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G001082F02LogPositive.hi = q11EdgeS000G001082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082F02AtanMagnitude : Rat := ((6133003887797076816701 : Rat) / 3293266175000000000)
def q11EdgeS000G001082F02AtanReduced : Rat := ((3293266175000000000 : Rat) / 6133003887797076816701)
def q11EdgeS000G001082F02AtanRatio : Rat := ((3293266175000000000 : Rat) / 6133003887797076816701)
def q11EdgeS000G001082F02AtanDown : Rat := ((590409613 : Rat) / 1099511627776)
def q11EdgeS000G001082F02AtanUp : Rat := ((295204807 : Rat) / 549755813888)
def q11EdgeS000G001082F02AtanIndex : Nat := 0
theorem q11EdgeS000G001082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082F02AtanArgument = q11EdgeS000G001082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082F02AtanArgument = N3.frac (6133003887797076816701) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (6133003887797076816701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133003887797076816701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082F02AtanMagnitude = N3.frac (6133003887797076816701) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133003887797076816701 : Int) * 3293266175000000000 = (6133003887797076816701 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082F02AtanArgument = q11EdgeS000G001082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082F02AtanMagnitude = q11EdgeS000G001082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G001082F02AtanMagnitude = N3.frac (6133003887797076816701) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (6133003887797076816701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6129710621622076816700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (6133003887797076816701 : Int) = (3293266175000000000 : Int) * 1 * (6133003887797076816701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082F02AtanMagnitude) = N3.frac (3293266175000000000) (6133003887797076816701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082F02AtanReduced = N3.frac (3293266175000000000) (6133003887797076816701) := rfl
  have hInt14 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 6133003887797076816701 = (3293266175000000000 : Int) * 6133003887797076816701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082F02AtanMagnitude) = q11EdgeS000G001082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082F02AtanIndex_exact : atIdx q11EdgeS000G001082F02AtanReduced = q11EdgeS000G001082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G001082F02AtanReduced = N3.frac (3293266175000000000) (6133003887797076816701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6133003887797076816701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133003887797076816700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 6133003887797076816701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6106657758397076816700 rfl
  have hBridge13 : q11EdgeS000G001082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082F02AtanIndex]
theorem q11EdgeS000G001082F02AtanRatio_exact : (q11EdgeS000G001082F02AtanReduced - (q11EdgeS000G001082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082F02AtanReduced * ((q11EdgeS000G001082F02AtanIndex : Rat) / 4)) = q11EdgeS000G001082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G001082F02AtanReduced = N3.frac (3293266175000000000) (6133003887797076816701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 6133003887797076816701) * (6133003887797076816701 : Int) = (3293266175000000000 : Int) * 6133003887797076816701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082F02AtanReduced - ((q11EdgeS000G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (6133003887797076816701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6133003887797076816701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082F02AtanReduced * ((q11EdgeS000G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082F02AtanReduced * ((q11EdgeS000G001082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (6133003887797076816701 : Int) = (3293266175000000000 : Int) * 6133003887797076816701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F02AtanReduced - ((q11EdgeS000G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F02AtanReduced * ((q11EdgeS000G001082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (6133003887797076816701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082F02AtanRatio = N3.frac (3293266175000000000) (6133003887797076816701) := rfl
  have hInt35 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6133003887797076816701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 6133003887797076816701 = (3293266175000000000 : Int) * 6133003887797076816701 := rfl
  have hBridge38 : ((q11EdgeS000G001082F02AtanReduced - ((q11EdgeS000G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F02AtanReduced * ((q11EdgeS000G001082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082F02AtanDown_exact : rdn q11EdgeS000G001082F02AtanRatio = q11EdgeS000G001082F02AtanDown := by
  have hBridge1 : q11EdgeS000G001082F02AtanRatio = N3.frac (3293266175000000000) (6133003887797076816701) := rfl
  have hInt2 : 0 < (6133003887797076816701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (590409613 : Int) * 6133003887797076816701 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 852123730920290653287 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((590409613 : Int)+1) * 6133003887797076816701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5280880156876786163413 rfl
  have hBridge5 : (rdn q11EdgeS000G001082F02AtanRatio) = N3.frac (590409613) 1099511627776 := root129_rdn_cert (590409613 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (590409613 : Int) * 1099511627776 = (590409613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082F02AtanRatio) = q11EdgeS000G001082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082F02AtanUp_exact : rup q11EdgeS000G001082F02AtanRatio = q11EdgeS000G001082F02AtanUp := by
  have hBridge1 : q11EdgeS000G001082F02AtanRatio = N3.frac (3293266175000000000) (6133003887797076816701) := rfl
  have hInt2 : 0 < (6133003887797076816701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((590409614 : Int)-1) * 6133003887797076816701 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852123730920290653286 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (590409614 : Int) * 6133003887797076816701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5280880156876786163414 rfl
  have hBridge5 : (rup q11EdgeS000G001082F02AtanRatio) = N3.frac (590409614) 1099511627776 := root129_rup_cert (590409614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F02AtanUp = N3.frac (295204807) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (590409614 : Int) * 549755813888 = (295204807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082F02AtanRatio) = q11EdgeS000G001082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082F02AtanH0 : Rat := ((8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G001082F02AtanH1 : Rat := ((2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G001082F02AtanH2 : Rat := ((1224424763711067630777806492923650943917147197312569728679251787761132210013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G001082F02AtanH3 : Rat := ((144688629647073313663234670731352711985668074888879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G001082F02AtanH4 : Rat := ((13298180878509320816480015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G001082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F02AtanP1 : Rat := ((348583511122809769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G001082F02AtanP2 : Rat := ((121510464226706041941320157361833361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G001082F02AtanP3 : Rat := ((42356544258307764107583169069978210454960875480903609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G001082F02AtanP4 : Rat := ((14764792916589608747182175639878389435659138203774323499638735132556321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G001082F02AtanP5 : Rat := ((5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G001082F02AtanP6 : Rat := ((1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G001082F02AtanH6_exact : hsum (-q11EdgeS000G001082F02AtanDown ^ 2) 6 0 = q11EdgeS000G001082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge8 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (-348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082F02AtanH5_exact : hsum (-q11EdgeS000G001082F02AtanDown ^ 2) 5 1 = q11EdgeS000G001082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge8 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (-348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-348583511122809769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH6)) = q11EdgeS000G001082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F02AtanDown ^ 2) 5 0 q11EdgeS000G001082F02AtanH6 q11EdgeS000G001082F02AtanH5 q11EdgeS000G001082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29c2c89837ab039d : q11EdgeS000G001082F02AtanH4 = N3.frac (13298180878509320816480015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanH4_exact : hsum (-q11EdgeS000G001082F02AtanDown ^ 2) 4 2 = q11EdgeS000G001082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge8 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (-348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F02AtanH4 = N3.frac (13298180878509320816480015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29c2c89837ab039d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-348583511122809769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-348583511122809769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH5) = N3.frac (-348583511122809769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-348583511122809769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298180878509320816480015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH5)) = N3.frac (13298180878509320816480015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298180878509320816480015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298180878509320816480015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH5)) = q11EdgeS000G001082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F02AtanDown ^ 2) 4 1 q11EdgeS000G001082F02AtanH5 q11EdgeS000G001082F02AtanH4 q11EdgeS000G001082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_006a90d17319b288 : q11EdgeS000G001082F02AtanH3 = N3.frac (144688629647073313663234670731352711985668074888879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanH3_exact : hsum (-q11EdgeS000G001082F02AtanDown ^ 2) 3 3 = q11EdgeS000G001082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge8 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (-348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F02AtanH3 = N3.frac (144688629647073313663234670731352711985668074888879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_006a90d17319b288
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F02AtanH4 = N3.frac (13298180878509320816480015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29c2c89837ab039d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-348583511122809769 : Int) * (13298180878509320816480015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4635526582176990018243937043851467035266535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH4) = N3.frac (-4635526582176990018243937043851467035266535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4635526582176990018243937043851467035266535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688629647073313663234670731352711985668074888879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH4)) = N3.frac (144688629647073313663234670731352711985668074888879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688629647073313663234670731352711985668074888879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688629647073313663234670731352711985668074888879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH4)) = q11EdgeS000G001082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F02AtanDown ^ 2) 3 2 q11EdgeS000G001082F02AtanH4 q11EdgeS000G001082F02AtanH3 q11EdgeS000G001082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_427e52e1b27893ce : q11EdgeS000G001082F02AtanH2 = N3.frac (1224424763711067630777806492923650943917147197312569728679251787761132210013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanH2_exact : hsum (-q11EdgeS000G001082F02AtanDown ^ 2) 2 4 = q11EdgeS000G001082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge8 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (-348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F02AtanH2 = N3.frac (1224424763711067630777806492923650943917147197312569728679251787761132210013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_427e52e1b27893ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F02AtanH3 = N3.frac (144688629647073313663234670731352711985668074888879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_006a90d17319b288
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-348583511122809769 : Int) * (144688629647073313663234670731352711985668074888879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-50436070541924683735018238317510259828644446841859804261946930658951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH3) = N3.frac (-50436070541924683735018238317510259828644446841859804261946930658951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-50436070541924683735018238317510259828644446841859804261946930658951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224424763711067630777806492923650943917147197312569728679251787761132210013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH3)) = N3.frac (1224424763711067630777806492923650943917147197312569728679251787761132210013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224424763711067630777806492923650943917147197312569728679251787761132210013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224424763711067630777806492923650943917147197312569728679251787761132210013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH3)) = q11EdgeS000G001082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F02AtanDown ^ 2) 2 3 q11EdgeS000G001082F02AtanH3 q11EdgeS000G001082F02AtanH2 q11EdgeS000G001082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f433fb601d1c4cb4 : q11EdgeS000G001082F02AtanH1 = N3.frac (2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanH1_exact : hsum (-q11EdgeS000G001082F02AtanDown ^ 2) 1 5 = q11EdgeS000G001082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge8 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (-348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F02AtanH1 = N3.frac (2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f433fb601d1c4cb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F02AtanH2 = N3.frac (1224424763711067630777806492923650943917147197312569728679251787761132210013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_427e52e1b27893ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-348583511122809769 : Int) * (1224424763711067630777806492923650943917147197312569728679251787761132210013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-426814283240120666684215246661122606691756970202122122896285090206293882249302569533156016997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH2) = N3.frac (-426814283240120666684215246661122606691756970202122122896285090206293882249302569533156016997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-426814283240120666684215246661122606691756970202122122896285090206293882249302569533156016997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH2)) = N3.frac (2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH2)) = q11EdgeS000G001082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F02AtanDown ^ 2) 1 4 q11EdgeS000G001082F02AtanH2 q11EdgeS000G001082F02AtanH1 q11EdgeS000G001082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f00bb88ed5fed98e : q11EdgeS000G001082F02AtanH0 = N3.frac (8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanH0_exact : hsum (-q11EdgeS000G001082F02AtanDown ^ 2) 0 6 = q11EdgeS000G001082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge8 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (-348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F02AtanH0 = N3.frac (8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f00bb88ed5fed98e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F02AtanH1 = N3.frac (2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f433fb601d1c4cb4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-348583511122809769 : Int) * (2467064599674367905045583386410586031243517031564963747166710160749573576982757585973951677255728283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-859978040321280254640590669517933796493742672502855996969147036436378828549086423618440606318599255251080157361996627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH1) = N3.frac (-859978040321280254640590669517933796493742672502855996969147036436378828549086423618440606318599255251080157361996627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-859978040321280254640590669517933796493742672502855996969147036436378828549086423618440606318599255251080157361996627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH1)) = N3.frac (8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F02AtanDown ^ 2)) * q11EdgeS000G001082F02AtanH1)) = q11EdgeS000G001082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F02AtanDown ^ 2) 0 5 q11EdgeS000G001082F02AtanH1 q11EdgeS000G001082F02AtanH0 q11EdgeS000G001082F02AtanH1_exact hBridge33
theorem q11EdgeS000G001082F02AtanP0_exact : (q11EdgeS000G001082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3634984168399151 : q11EdgeS000G001082F02AtanP1 = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanP1_exact : (q11EdgeS000G001082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G001082F02AtanP1 = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3634984168399151
  have hBridge2 : q11EdgeS000G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge10 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (348583511122809769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F02AtanP0 * (q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (348583511122809769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (348583511122809769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F02AtanP0 * (q11EdgeS000G001082F02AtanDown ^ 2)) = q11EdgeS000G001082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02AtanDown ^ 2) 0 q11EdgeS000G001082F02AtanP0 q11EdgeS000G001082F02AtanP1 q11EdgeS000G001082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_68967e591948f733 : q11EdgeS000G001082F02AtanP2 = N3.frac (121510464226706041941320157361833361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanP2_exact : (q11EdgeS000G001082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G001082F02AtanP2 = N3.frac (121510464226706041941320157361833361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68967e591948f733
  have hBridge2 : q11EdgeS000G001082F02AtanP1 = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3634984168399151
  have hBridge3 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge10 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (348583511122809769 : Int) * (348583511122809769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (121510464226706041941320157361833361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F02AtanP1 * (q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (121510464226706041941320157361833361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121510464226706041941320157361833361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (121510464226706041941320157361833361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F02AtanP1 * (q11EdgeS000G001082F02AtanDown ^ 2)) = q11EdgeS000G001082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02AtanDown ^ 2) 1 q11EdgeS000G001082F02AtanP1 q11EdgeS000G001082F02AtanP2 q11EdgeS000G001082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_81a9805db43041d5 : q11EdgeS000G001082F02AtanP3 = N3.frac (42356544258307764107583169069978210454960875480903609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanP3_exact : (q11EdgeS000G001082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G001082F02AtanP3 = N3.frac (42356544258307764107583169069978210454960875480903609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81a9805db43041d5
  have hBridge2 : q11EdgeS000G001082F02AtanP2 = N3.frac (121510464226706041941320157361833361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68967e591948f733
  have hBridge3 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge10 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121510464226706041941320157361833361 : Int) * (348583511122809769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (42356544258307764107583169069978210454960875480903609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F02AtanP2 * (q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (42356544258307764107583169069978210454960875480903609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42356544258307764107583169069978210454960875480903609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (42356544258307764107583169069978210454960875480903609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F02AtanP2 * (q11EdgeS000G001082F02AtanDown ^ 2)) = q11EdgeS000G001082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02AtanDown ^ 2) 2 q11EdgeS000G001082F02AtanP2 q11EdgeS000G001082F02AtanP3 q11EdgeS000G001082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4639a33fbf6ea9f2 : q11EdgeS000G001082F02AtanP4 = N3.frac (14764792916589608747182175639878389435659138203774323499638735132556321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanP4_exact : (q11EdgeS000G001082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G001082F02AtanP4 = N3.frac (14764792916589608747182175639878389435659138203774323499638735132556321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4639a33fbf6ea9f2
  have hBridge2 : q11EdgeS000G001082F02AtanP3 = N3.frac (42356544258307764107583169069978210454960875480903609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81a9805db43041d5
  have hBridge3 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge10 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42356544258307764107583169069978210454960875480903609 : Int) * (348583511122809769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14764792916589608747182175639878389435659138203774323499638735132556321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F02AtanP3 * (q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (14764792916589608747182175639878389435659138203774323499638735132556321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14764792916589608747182175639878389435659138203774323499638735132556321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14764792916589608747182175639878389435659138203774323499638735132556321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F02AtanP3 * (q11EdgeS000G001082F02AtanDown ^ 2)) = q11EdgeS000G001082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02AtanDown ^ 2) 3 q11EdgeS000G001082F02AtanP3 q11EdgeS000G001082F02AtanP4 q11EdgeS000G001082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e7de446473cbec62 : q11EdgeS000G001082F02AtanP5 = N3.frac (5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanP5_exact : (q11EdgeS000G001082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G001082F02AtanP5 = N3.frac (5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7de446473cbec62
  have hBridge2 : q11EdgeS000G001082F02AtanP4 = N3.frac (14764792916589608747182175639878389435659138203774323499638735132556321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4639a33fbf6ea9f2
  have hBridge3 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge10 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14764792916589608747182175639878389435659138203774323499638735132556321 : Int) * (348583511122809769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F02AtanP4 * (q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F02AtanP4 * (q11EdgeS000G001082F02AtanDown ^ 2)) = q11EdgeS000G001082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02AtanDown ^ 2) 4 q11EdgeS000G001082F02AtanP4 q11EdgeS000G001082F02AtanP5 q11EdgeS000G001082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3729e2b32577f03b : q11EdgeS000G001082F02AtanP6 = N3.frac (1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanP6_exact : (q11EdgeS000G001082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G001082F02AtanP6 = N3.frac (1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3729e2b32577f03b
  have hBridge2 : q11EdgeS000G001082F02AtanP5 = N3.frac (5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7de446473cbec62
  have hBridge3 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (590409613 : Int) * (590409613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (348583511122809769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F02AtanDown ^ 2) = (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanDown) := pow_two q11EdgeS000G001082F02AtanDown
  have hBridge10 : (q11EdgeS000G001082F02AtanDown ^ 2) = N3.frac (348583511122809769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5146763355865996770628280259209302993758263188991226262698477121227437424504457161499849 : Int) * (348583511122809769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F02AtanP5 * (q11EdgeS000G001082F02AtanDown ^ 2)) = N3.frac (1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F02AtanP5 * (q11EdgeS000G001082F02AtanDown ^ 2)) = q11EdgeS000G001082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F02AtanDown ^ 2) 5 q11EdgeS000G001082F02AtanP5 q11EdgeS000G001082F02AtanP6 q11EdgeS000G001082F02AtanP5_exact hBridge19
def q11EdgeS000G001082F02AtanSeries : QI := ⟨((83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Rat) / (45045 * 2 ^ 520)), ((83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G001082F02AtanShifted : QI := ⟨((83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Rat) / (45045 * 2 ^ 520)), ((83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G001082F02AtanPositive : QI := ⟨((4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G001082F02AtanValue : QI := ⟨((1726518416621 : Rat) / 1099511627776), ((1726518416623 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d4fee720b364edde : q11EdgeS000G001082F02AtanSeries.lo = N3.frac (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d261fd73523fab9 : q11EdgeS000G001082F02AtanSeries.hi = N3.frac (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanSeries_exact : atser q11EdgeS000G001082F02AtanRatio = q11EdgeS000G001082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082F02AtanRatio q11EdgeS000G001082F02AtanDown q11EdgeS000G001082F02AtanUp q11EdgeS000G001082F02AtanH0 q11EdgeS000G001082F02AtanP6 q11EdgeS000G001082F02AtanSeries
    q11EdgeS000G001082F02AtanDown_exact q11EdgeS000G001082F02AtanUp_exact q11EdgeS000G001082F02AtanH0_exact q11EdgeS000G001082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F02AtanDown = N3.frac (590409613) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082F02AtanUp = N3.frac (295204807) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G001082F02AtanH0 = N3.frac (8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f00bb88ed5fed98e
  have hBridge7 : q11EdgeS000G001082F02AtanP6 = N3.frac (1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3729e2b32577f03b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (590409613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590409613 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (590409613 : Int) * (8947494967593097941877505290399766626618634078410586969102237701266307573909526190305297530675071267326149239805412702551213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (5282687041136088497334994391910378829312223244823006307530495118638650264650892255031515066935724455689451317453757909018545780010569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanH0) = N3.frac (5282687041136088497334994391910378829312223244823006307530495118638650264650892255031515066935724455689451317453757909018545780010569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (590409613 : Int) * (1794076841505984418651835467002774004927821090995078942928059329619366058876287699070058713864031149224881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1059240213685810597800260159812782070175894943267642343598604595641609352126484235284613825139740365433807241181053 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanP6) = N3.frac (1059240213685810597800260159812782070175894943267642343598604595641609352126484235284613825139740365433807241181053) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1059240213685810597800260159812782070175894943267642343598604595641609352126484235284613825139740365433807241181053 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1059240213685810597800260159812782070175894943267642343598604595641609352126484235284613825139740365433807241181053 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanP6) / (13 : Rat)) = N3.frac (1059240213685810597800260159812782070175894943267642343598604595641609352126484235284613825139740365433807241181053) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((5282687041136088497334994391910378829312223244823006307530495118638650264650892255031515066935724455689451317453757909018545780010569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1059240213685810597800260159812782070175894943267642343598604595641609352126484235284613825139740365433807241181053 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanH0) - ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanP6) / (13 : Rat))) = N3.frac (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((5282687041136088497334994391910378829312223244823006307530495118638650264650892255031515066935724455689451317453757909018545780010569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1059240213685810597800260159812782070175894943267642343598604595641609352126484235284613825139740365433807241181053 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (83022897892649338694481740046508556166899789756457308404664668892233336419577853154391276607820642970738111866984810660868906194465023193025481308392436812517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanH0) + ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanP6) / (13 : Rat))) = N3.frac (83022897892649338694481740046508556166899789756457308404664668892233336419577853154391276607820642970738111866984810660868906194465023193025481308392436812517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((295204807 : Int) * 1099511627776 - (590409613 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G001082F02AtanUp - q11EdgeS000G001082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((83022897892649338694481740046508556166899789756457308404664668892233336419577853154391276607820642970738111866984810660868906194465023193025481308392436812517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanH0) + ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F02AtanUp - q11EdgeS000G001082F02AtanDown)) = N3.frac (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082F02AtanSeries.lo = N3.frac (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4fee720b364edde
  have hBridge52 : q11EdgeS000G001082F02AtanSeries.hi = N3.frac (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d261fd73523fab9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanH0) - ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanP6) / (13 : Rat))) = q11EdgeS000G001082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanH0) + ((q11EdgeS000G001082F02AtanDown * q11EdgeS000G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F02AtanUp - q11EdgeS000G001082F02AtanDown)) = q11EdgeS000G001082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a3d64394233c45d2 : q11EdgeS000G001082F02AtanShifted.lo = N3.frac (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1765783cd6be6389 : q11EdgeS000G001082F02AtanShifted.hi = N3.frac (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanShifted_exact : atanS q11EdgeS000G001082F02AtanReduced = q11EdgeS000G001082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082F02AtanReduced q11EdgeS000G001082F02AtanRatio q11EdgeS000G001082F02AtanIndex q11EdgeS000G001082F02AtanSeries q11EdgeS000G001082F02AtanShifted
    q11EdgeS000G001082F02AtanIndex_exact q11EdgeS000G001082F02AtanRatio_exact q11EdgeS000G001082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F02AtanSeries.lo = N3.frac (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4fee720b364edde
  have hBridge5 : q11EdgeS000G001082F02AtanSeries.hi = N3.frac (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d261fd73523fab9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082F02AtanSeries.lo) = N3.frac (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082F02AtanSeries.hi) = N3.frac (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082F02AtanShifted.lo = N3.frac (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3d64394233c45d2
  have hBridge17 : q11EdgeS000G001082F02AtanShifted.hi = N3.frac (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1765783cd6be6389
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082F02AtanSeries.lo) = q11EdgeS000G001082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082F02AtanSeries.hi) = q11EdgeS000G001082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0a8de165407da2e9 : q11EdgeS000G001082F02AtanPositive.lo = N3.frac (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1654c698484636a : q11EdgeS000G001082F02AtanPositive.hi = N3.frac (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F02AtanPositive_exact : atanP q11EdgeS000G001082F02AtanMagnitude = q11EdgeS000G001082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082F02AtanMagnitude q11EdgeS000G001082F02AtanReduced q11EdgeS000G001082F02AtanShifted q11EdgeS000G001082F02AtanPositive
    q11EdgeS000G001082F02AtanReduced_exact q11EdgeS000G001082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F02AtanMagnitude = N3.frac (6133003887797076816701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (6133003887797076816701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6129710621622076816700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082F02AtanShifted.lo = N3.frac (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3d64394233c45d2
  have hBridge24 : q11EdgeS000G001082F02AtanShifted.hi = N3.frac (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1765783cd6be6389
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (83022898033268502143465610109092603382932965998902911741008294382684061665902723129527618966139831383233107707879214773232667522790477257499022120014277790437 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F02AtanShifted.hi) = N3.frac (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (83022897892649338694481740046508556166892449221776465737221913089325833839831534202434431846379504640890315514174574125118383820656804792293025024211052115227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F02AtanShifted.lo) = N3.frac (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082F02AtanPositive.lo = N3.frac (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a8de165407da2e9
  have hBridge46 : q11EdgeS000G001082F02AtanPositive.hi = N3.frac (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1654c698484636a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F02AtanShifted.hi) = q11EdgeS000G001082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F02AtanShifted.lo) = q11EdgeS000G001082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082F02AtanValue_exact : atanI q11EdgeS000G001082F02AtanArgument = q11EdgeS000G001082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082F02AtanArgument q11EdgeS000G001082F02AtanMagnitude q11EdgeS000G001082F02AtanPositive q11EdgeS000G001082F02AtanValue
    q11EdgeS000G001082F02AtanMagnitude_exact q11EdgeS000G001082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F02AtanArgument = N3.frac (6133003887797076816701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (6133003887797076816701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133003887797076816701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F02AtanPositive.lo = N3.frac (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a8de165407da2e9
  have hBridge10 : q11EdgeS000G001082F02AtanPositive.hi = N3.frac (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1654c698484636a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726518416621 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1666043283368345003513040855615541808283603468168114364839169205768511147717586128990112464968692714276686036926102493158931891701244089555474960156856039360112748749737951232 rfl
  have hInt13 : (4630691059581540523267553137001357801825512627735441881406715090090713081150014390520623937286137217776140275712344529122729729285740851201600903052186339548331287993060061807 : Int) * 1099511627776 < ((1726518416621 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1282954315285289207181841742256442267948369351112082704006327987749295789463385177504225561207714340900547776804416374813271934720944061046268710348412799039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G001082F02AtanPositive.lo) = N3.frac (1726518416621) 1099511627776 := root129_rdn_cert (1726518416621 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726518416623 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1666043299580630753528903340711752316750677680408084002527746733311595452008946043749344215757557388889554061465780281690654317722566118725889811323078305465878453218101428223 rfl
  have hInt17 : (4630691059584222620973814693561188321191670918989746382743452544772696002907550424250646847763968655247758823909665327838712072283648619653118225534665841582071398252324687249 : Int) * 1099511627776 ≤ (1726518416623 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1282954299073003457165979257160231759481295138872113066317750460206211485172025262744993810418849666287679752264738586281549508699622031875853859182190532934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G001082F02AtanPositive.hi) = N3.frac (1726518416623) 1099511627776 := root129_rup_cert (1726518416623 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082F02AtanValue.lo = N3.frac (1726518416621) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082F02AtanValue.hi = N3.frac (1726518416623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726518416621 : Int) * 1099511627776 = (1726518416621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082F02AtanPositive.lo) = q11EdgeS000G001082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726518416623 : Int) * 1099511627776 = (1726518416623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082F02AtanPositive.hi) = q11EdgeS000G001082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082F02 : EV := ⟨⟨((1595149552619 : Rat) / 549755813888), ((3190299105345 : Rat) / 1099511627776)⟩, ⟨((3497634294489 : Rat) / 2199023255552), ((874408573633 : Rat) / 549755813888)⟩, ⟨((1726518416621 : Rat) / 1099511627776), ((1726518416623 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082F02AtU_exact : edge q11EdgeS000G001082F02U q11EdgeS000G001082Y = q11EdgeS000G001082F02 := by
  refine q11Edge082_exact q11EdgeS000G001082F02U q11EdgeS000G001082Y q11EdgeS000G001082F02LogArgument q11EdgeS000G001082F02AtanArgument q11EdgeS000G001082F02LogValue q11EdgeS000G001082F02AtanValue q11EdgeS000G001082F02
    q11EdgeS000G001082F02LogArgument_exact q11EdgeS000G001082F02AtanArgument_exact q11EdgeS000G001082F02LogValue_exact q11EdgeS000G001082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F02U = N3.frac (6133003887797076816701) (1250001654522545245000) := rfl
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
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (6133003887797076816701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133003887797076816701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082F02LogValue.lo = N3.frac (3497634294489) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082F02LogValue.hi = N3.frac (874408573633) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497634294489 : Int) * (2199023255552 : Int) = (3497634294489 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.lo) = N3.frac (3497634294489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (874408573633 : Int) * (549755813888 : Int) = (874408573633 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.hi) = N3.frac (874408573633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082F02AtanValue.lo = N3.frac (1726518416621) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082F02AtanValue.hi = N3.frac (1726518416623) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497634294489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298611038937 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298611038937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6133003887797076816701 : Int) * (1298611038937 : Int) * (2748782707773553828841117450240000 : Int) = (7964386550536822101167682322886837 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.lo) - (1 : Rat))) = N3.frac (7964386550536822101167682322886837) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1726518416621 : Int) * (4294972980896177857564246016 : Int) = (17768389693664053420859375 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082F02AtanValue.lo) = N3.frac (17768389693664053420859375) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7964386550536822101167682322886837 : Int) * 4294972980896177857564246016 + (17768389693664053420859375 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (7975758319940767095357032322886837 : Int) * 2748782707773553828841117450240000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F02AtanValue.lo)) = N3.frac (7975758319940767095357032322886837) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((874408573633 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324652759745 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.hi) - (1 : Rat)) = N3.frac (324652759745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137439135388677691442055872512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6133003887797076816701 : Int) * (324652759745 : Int) * (137439135388677691442055872512000 : Int) = (398219327540027063417147831300249 : Int) * 1250001654522545245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.hi) - (1 : Rat))) = N3.frac (398219327540027063417147831300249) (137439135388677691442055872512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1726518416623 : Int) * (4294972980896177857564246016 : Int) = (17768389693684636334453125 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082F02AtanValue.hi) = N3.frac (17768389693684636334453125) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137439135388677691442055872512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137439135388677691442055872512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((398219327540027063417147831300249 : Int) * 4294972980896177857564246016 + (17768389693684636334453125 : Int) * 137439135388677691442055872512000) * (137439135388677691442055872512000 : Int) = (398787916010224971779850331300249 : Int) * 137439135388677691442055872512000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F02AtanValue.hi)) = N3.frac (398787916010224971779850331300249) (137439135388677691442055872512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3190299105238 : Int) * 2748782707773553828841117450240000 ≤ (7975758319940767095357032322886837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2392221646864021261212580956864512 rfl
  have hInt80 : (7975758319940767095357032322886837 : Int) * 1099511627776 < ((3190299105238 : Int)+1) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356561060909532567628536493375487 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F02AtanValue.lo))) = N3.frac (3190299105238) 1099511627776 := root129_rdn_cert (3190299105238 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137439135388677691442055872512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3190299105345 : Int)-1) * 137439135388677691442055872512000 < (398787916010224971779850331300249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49901466864766394494738679988223 rfl
  have hInt84 : (398787916010224971779850331300249 : Int) * 1099511627776 ≤ (3190299105345 : Int) * 137439135388677691442055872512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87537668523911296947317192523776 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F02AtanValue.hi))) = N3.frac (3190299105345) 1099511627776 := root129_rup_cert (3190299105345 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082F02.g.lo = N3.frac (1595149552619) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3190299105238 : Int) * 549755813888 = (1595149552619 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F02AtanValue.lo))) = q11EdgeS000G001082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082F02.g.hi = N3.frac (3190299105345) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3190299105345 : Int) * 1099511627776 = (3190299105345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F02AtanValue.hi))) = q11EdgeS000G001082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082F02.l.lo = N3.frac (3497634294489) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497634294489 : Int) * 2199023255552 = (3497634294489 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.lo) = q11EdgeS000G001082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082F02.l.hi = N3.frac (874408573633) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (874408573633 : Int) * 549755813888 = (874408573633 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F02LogValue.hi) = q11EdgeS000G001082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082F02.a.lo = N3.frac (1726518416621) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726518416621 : Int) * 1099511627776 = (1726518416621 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082F02AtanValue.lo = q11EdgeS000G001082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082F02.a.hi = N3.frac (1726518416623) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726518416623 : Int) * 1099511627776 = (1726518416623 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082F02AtanValue.hi = q11EdgeS000G001082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082F02_exact : edge (q11EdgeS000G001082X + frequencyEdge 2) q11EdgeS000G001082Y = q11EdgeS000G001082F02 := by
  rw [q11EdgeS000G001082F02U_exact]
  exact q11EdgeS000G001082F02AtU_exact

end Li2Lean.P0.Q11Data
end
