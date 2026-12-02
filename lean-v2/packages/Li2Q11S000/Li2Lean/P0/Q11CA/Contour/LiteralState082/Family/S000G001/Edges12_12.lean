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
def q11EdgeS000G001082F03U : Rat := ((7383005542319622061701 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082F03LogArgument : Rat := ((54508781683524356069000681156209997851013401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082F03AtanArgument : Rat := ((7383005542319622061701 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082F03U_exact : q11EdgeS000G001082X + frequencyEdge 3 = q11EdgeS000G001082F03U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 2 + (7 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (7383005542319622061701 : Int) * 1250001654522545245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G001082X + frequencyEdge 3) = N3.frac (7383005542319622061701) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082F03U = N3.frac (7383005542319622061701) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7383005542319622061701 : Int) * 1250001654522545245000 = (7383005542319622061701 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X + frequencyEdge 3) = q11EdgeS000G001082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082F03LogArgument_exact : q11EdgeS000G001082F03U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082F03LogArgument := by
  have hBridge1 : q11EdgeS000G001082F03U = N3.frac (7383005542319622061701) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7383005542319622061701 : Int) * (7383005542319622061701 : Int) * (1562504136309100557352723993072110025000000 : Int) = (54508770837922256669870056156209997851013401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082F03U * q11EdgeS000G001082F03U) = N3.frac (54508770837922256669870056156209997851013401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03U ^ 2) = (q11EdgeS000G001082F03U * q11EdgeS000G001082F03U) := pow_two q11EdgeS000G001082F03U
  have hBridge8 : (q11EdgeS000G001082F03U ^ 2) = N3.frac (54508770837922256669870056156209997851013401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54508770837922256669870056156209997851013401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (54508781683524356069000681156209997851013401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082F03U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (54508781683524356069000681156209997851013401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082F03LogArgument = N3.frac (54508781683524356069000681156209997851013401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54508781683524356069000681156209997851013401 : Int) * 1562504136309100557352723993072110025000000 = (54508781683524356069000681156209997851013401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082F03U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082F03AtanArgument_exact : q11EdgeS000G001082F03U / q11EdgeS000G001082Y = q11EdgeS000G001082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G001082F03U = N3.frac (7383005542319622061701) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7383005542319622061701 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (7383005542319622061701 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082F03U / q11EdgeS000G001082Y) = N3.frac (7383005542319622061701) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082F03AtanArgument = N3.frac (7383005542319622061701) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7383005542319622061701 : Int) * 3293266175000000000 = (7383005542319622061701 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082F03U / q11EdgeS000G001082Y) = q11EdgeS000G001082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082F03LogK : Int := 5
def q11EdgeS000G001082F03LogDown : Rat := ((599328806203 : Rat) / 549755813888)
def q11EdgeS000G001082F03LogUp : Rat := ((1198657612407 : Rat) / 1099511627776)
def q11EdgeS000G001082F03LogY : Rat := ((49572992315 : Rat) / 1149084620091)
theorem q11EdgeS000G001082F03LogK_exact : logRed q11EdgeS000G001082F03LogArgument = q11EdgeS000G001082F03LogK := by
  have hBridge1 : q11EdgeS000G001082F03LogArgument = N3.frac (54508781683524356069000681156209997851013401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-706602857260467896770826353015656425453399 : Int) * 54508781683524356069000681156209997851013401 + (24650213710375722647909847428818666239719322 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082F03LogArgument.num = (54508781683524356069000681156209997851013401 : Int) ∧ q11EdgeS000G001082F03LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (-706602857260467896770826353015656425453399) (24650213710375722647909847428818666239719322) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54508781683524356069000681156209997851013401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54508781683524356069000681156209997851013401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54508781683524356069000681156209997851013401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50000132361891217835287167778307520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54508781683524356069000681156209997851013401 : Int) * 1 * (50000132361891217835287167778307520800000000 : Int) = (54508781683524356069000681156209997851013401 : Int) * 1562504136309100557352723993072110025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082F03LogArgument / pow2z (5 : Int)) = N3.frac (54508781683524356069000681156209997851013401) (50000132361891217835287167778307520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50000132361891217835287167778307520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000132361891217835287167778307520799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54508781683524356069000681156209997851013401 : Int) * 3 ≤ (4 : Int) * 50000132361891217835287167778307520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36474184396991803134146627644600089646959797 rfl
  have hBridge42 : (q11EdgeS000G001082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50000132361891217835287167778307520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000132361891217835287167778307520799999999 rfl
  have hInt45 : (2 : Int) * 50000132361891217835287167778307520800000000 ≤ (54508781683524356069000681156209997851013401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63526080326790632536427707912014951953040203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G001082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54508781683524356069000681156209997851013401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G001082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G001082F03LogDown_exact : rdn (q11EdgeS000G001082F03LogArgument / pow2z q11EdgeS000G001082F03LogK) = q11EdgeS000G001082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogArgument = N3.frac (54508781683524356069000681156209997851013401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000132361891217835287167778307520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54508781683524356069000681156209997851013401 : Int) * 1 * (50000132361891217835287167778307520800000000 : Int) = (54508781683524356069000681156209997851013401 : Int) * 1562504136309100557352723993072110025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F03LogArgument / pow2z q11EdgeS000G001082F03LogK) = N3.frac (54508781683524356069000681156209997851013401) (50000132361891217835287167778307520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000132361891217835287167778307520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198657612406 : Int) * 50000132361891217835287167778307520800000000 ≤ (54508781683524356069000681156209997851013401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49977708824203207201196066292023419899826176 rfl
  have hInt18 : (54508781683524356069000681156209997851013401 : Int) * 1099511627776 < ((1198657612406 : Int)+1) * 50000132361891217835287167778307520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22423537688010634091101486284100900173823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082F03LogArgument / pow2z q11EdgeS000G001082F03LogK)) = N3.frac (1198657612406) 1099511627776 := root129_rdn_cert (1198657612406 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F03LogDown = N3.frac (599328806203) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198657612406 : Int) * 549755813888 = (599328806203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082F03LogArgument / pow2z q11EdgeS000G001082F03LogK)) = q11EdgeS000G001082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F03LogUp_exact : rup (q11EdgeS000G001082F03LogArgument / pow2z q11EdgeS000G001082F03LogK) = q11EdgeS000G001082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogArgument = N3.frac (54508781683524356069000681156209997851013401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000132361891217835287167778307520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54508781683524356069000681156209997851013401 : Int) * 1 * (50000132361891217835287167778307520800000000 : Int) = (54508781683524356069000681156209997851013401 : Int) * 1562504136309100557352723993072110025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F03LogArgument / pow2z q11EdgeS000G001082F03LogK) = N3.frac (54508781683524356069000681156209997851013401) (50000132361891217835287167778307520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000132361891217835287167778307520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198657612407 : Int)-1) * 50000132361891217835287167778307520800000000 < (54508781683524356069000681156209997851013401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49977708824203207201196066292023419899826175 rfl
  have hInt18 : (54508781683524356069000681156209997851013401 : Int) * 1099511627776 ≤ (1198657612407 : Int) * 50000132361891217835287167778307520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22423537688010634091101486284100900173824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082F03LogArgument / pow2z q11EdgeS000G001082F03LogK)) = N3.frac (1198657612407) 1099511627776 := root129_rup_cert (1198657612407 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F03LogUp = N3.frac (1198657612407) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198657612407 : Int) * 1099511627776 = (1198657612407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082F03LogArgument / pow2z q11EdgeS000G001082F03LogK)) = q11EdgeS000G001082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F03LogY_exact : logCoordinate q11EdgeS000G001082F03LogDown = q11EdgeS000G001082F03LogY := by
  have hBridge1 : q11EdgeS000G001082F03LogDown = N3.frac (599328806203) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599328806203 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49572992315 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082F03LogDown - (1 : Rat)) = N3.frac (49572992315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599328806203 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1149084620091 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082F03LogDown + (1 : Rat)) = N3.frac (1149084620091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49572992315 : Int) * 549755813888 * (1149084620091 : Int) = (49572992315 : Int) * 549755813888 * (1149084620091 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082F03LogDown - (1 : Rat)) / (q11EdgeS000G001082F03LogDown + (1 : Rat))) = N3.frac (49572992315) (1149084620091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082F03LogDown = ((q11EdgeS000G001082F03LogDown - (1 : Rat)) / (q11EdgeS000G001082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082F03LogDown = N3.frac (49572992315) (1149084620091) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt23 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49572992315 : Int) * 1149084620091 = (49572992315 : Int) * 1149084620091 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082F03LogDown = q11EdgeS000G001082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082F03LogH0 : Rat := ((4015963605777100755046884270553422899290429425619471296741620779535986591250833447530648605788785440900738239475802594476 : Rat) / 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401)
def q11EdgeS000G001082F03LogH1 : Rat := ((1014332153326953226088682147242185081137248092698142616028372197155566559985419335470841171098027 : Rat) / 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521)
def q11EdgeS000G001082F03LogH2 : Rat := ((2305100570545992890204847770949250462231283855642505334874069938922120416 : Rat) / 11510178947361677556352797149283639869649054915803422921080556474854860205)
def q11EdgeS000G001082F03LogH3 : Rat := ((1745971795120385791641607360935059013440905694261 : Rat) / 12204109271859590792419632508593300999102264584727)
def q11EdgeS000G001082F03LogH4 : Rat := ((146934014540707305564284 : Rat) / 1320395464129677800848281)
def q11EdgeS000G001082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F03LogP1 : Rat := ((2457481567063049059225 : Rat) / 1320395464129677800848281)
def q11EdgeS000G001082F03LogP2 : Rat := ((6039215652454659290728232795019157557600625 : Rat) / 1743444181694227256059947501227614428443180654961)
def q11EdgeS000G001082F03LogP3 : Rat := ((14841261145425970375574086930492789952545026835038143154522015625 : Rat) / 2302035789472335511270559429856727973929810983160684584216111294970972041)
def q11EdgeS000G001082F03LogP4 : Rat := ((36472125696853356113993039018604307635038146556780082880546620287006971264707000390625 : Rat) / 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521)
def q11EdgeS000G001082F03LogP5 : Rat := ((89629576611623685765347195800303019048225327374053212339068239510303873946365220145079121929275613759765625 : Rat) / 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401)
def q11EdgeS000G001082F03LogP6 : Rat := ((220263032386730586193038957621616647126164602405194145197148847264780291006085709102620323136147555128065484111022062812744140625 : Rat) / 5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681)
theorem q11EdgeS000G001082F03LogH6_exact : hsum (q11EdgeS000G001082F03LogY ^ 2) 6 0 = q11EdgeS000G001082F03LogH6 := by
  have hBridge1 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt2 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge6 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge8 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082F03LogH5_exact : hsum (q11EdgeS000G001082F03LogY ^ 2) 5 1 = q11EdgeS000G001082F03LogH5 := by
  have hBridge1 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt2 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge6 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge8 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2457481567063049059225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320395464129677800848281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH6)) = q11EdgeS000G001082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 5 0 q11EdgeS000G001082F03LogH6 q11EdgeS000G001082F03LogH5 q11EdgeS000G001082F03LogH6_exact hBridge32
theorem q11EdgeS000G001082F03LogH4_exact : hsum (q11EdgeS000G001082F03LogY ^ 2) 4 2 = q11EdgeS000G001082F03LogH4 := by
  have hBridge1 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt2 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge6 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge8 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogH4 = N3.frac (146934014540707305564284) (1320395464129677800848281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2457481567063049059225 : Int) * (1 : Int) * (1320395464129677800848281 : Int) = (223407415187549914475 : Int) * 1320395464129677800848281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH5) = N3.frac (223407415187549914475) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1320395464129677800848281 + (223407415187549914475 : Int) * 9) * (1320395464129677800848281 : Int) = (146934014540707305564284 : Int) * 9 * 1320395464129677800848281 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH5)) = N3.frac (146934014540707305564284) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146934014540707305564284 : Int) * 1320395464129677800848281 = (146934014540707305564284 : Int) * 1320395464129677800848281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH5)) = q11EdgeS000G001082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 4 1 q11EdgeS000G001082F03LogH5 q11EdgeS000G001082F03LogH4 q11EdgeS000G001082F03LogH5_exact hBridge32
theorem q11EdgeS000G001082F03LogH3_exact : hsum (q11EdgeS000G001082F03LogY ^ 2) 3 3 = q11EdgeS000G001082F03LogH3 := by
  have hBridge1 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt2 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge6 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge8 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogH3 = N3.frac (1745971795120385791641607360935059013440905694261) (12204109271859590792419632508593300999102264584727) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F03LogH4 = N3.frac (146934014540707305564284) (1320395464129677800848281) := rfl
  have hInt19 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1743444181694227256059947501227614428443180654961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2457481567063049059225 : Int) * (146934014540707305564284 : Int) * (1743444181694227256059947501227614428443180654961 : Int) = (361087632308362225951408529634940713960719900 : Int) * 1320395464129677800848281 * 1320395464129677800848281 := rfl
  have hBridge23 : ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH4) = N3.frac (361087632308362225951408529634940713960719900) (1743444181694227256059947501227614428443180654961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1743444181694227256059947501227614428443180654961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12204109271859590792419632508593300999102264584727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1743444181694227256059947501227614428443180654961 + (361087632308362225951408529634940713960719900 : Int) * 7) * (12204109271859590792419632508593300999102264584727 : Int) = (1745971795120385791641607360935059013440905694261 : Int) * 7 * 1743444181694227256059947501227614428443180654961 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH4)) = N3.frac (1745971795120385791641607360935059013440905694261) (12204109271859590792419632508593300999102264584727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12204109271859590792419632508593300999102264584727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12204109271859590792419632508593300999102264584727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1745971795120385791641607360935059013440905694261 : Int) * 12204109271859590792419632508593300999102264584727 = (1745971795120385791641607360935059013440905694261 : Int) * 12204109271859590792419632508593300999102264584727 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH4)) = q11EdgeS000G001082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 3 2 q11EdgeS000G001082F03LogH4 q11EdgeS000G001082F03LogH3 q11EdgeS000G001082F03LogH4_exact hBridge32
theorem q11EdgeS000G001082F03LogH2_exact : hsum (q11EdgeS000G001082F03LogY ^ 2) 2 4 = q11EdgeS000G001082F03LogH2 := by
  have hBridge1 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt2 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge6 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge8 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogH2 = N3.frac (2305100570545992890204847770949250462231283855642505334874069938922120416) (11510178947361677556352797149283639869649054915803422921080556474854860205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F03LogH3 = N3.frac (1745971795120385791641607360935059013440905694261) (12204109271859590792419632508593300999102264584727) := rfl
  have hInt19 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12204109271859590792419632508593300999102264584727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2302035789472335511270559429856727973929810983160684584216111294970972041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2457481567063049059225 : Int) * (1745971795120385791641607360935059013440905694261 : Int) * (2302035789472335511270559429856727973929810983160684584216111294970972041 : Int) = (612956214731475786857668218504497660294574496364150131591728790229675 : Int) * 1320395464129677800848281 * 12204109271859590792419632508593300999102264584727 := rfl
  have hBridge23 : ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH3) = N3.frac (612956214731475786857668218504497660294574496364150131591728790229675) (2302035789472335511270559429856727973929810983160684584216111294970972041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2302035789472335511270559429856727973929810983160684584216111294970972041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11510178947361677556352797149283639869649054915803422921080556474854860205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2302035789472335511270559429856727973929810983160684584216111294970972041 + (612956214731475786857668218504497660294574496364150131591728790229675 : Int) * 5) * (11510178947361677556352797149283639869649054915803422921080556474854860205 : Int) = (2305100570545992890204847770949250462231283855642505334874069938922120416 : Int) * 5 * 2302035789472335511270559429856727973929810983160684584216111294970972041 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH3)) = N3.frac (2305100570545992890204847770949250462231283855642505334874069938922120416) (11510178947361677556352797149283639869649054915803422921080556474854860205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11510178947361677556352797149283639869649054915803422921080556474854860205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11510178947361677556352797149283639869649054915803422921080556474854860205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2305100570545992890204847770949250462231283855642505334874069938922120416 : Int) * 11510178947361677556352797149283639869649054915803422921080556474854860205 = (2305100570545992890204847770949250462231283855642505334874069938922120416 : Int) * 11510178947361677556352797149283639869649054915803422921080556474854860205 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH3)) = q11EdgeS000G001082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 2 3 q11EdgeS000G001082F03LogH3 q11EdgeS000G001082F03LogH2 q11EdgeS000G001082F03LogH3_exact hBridge32
theorem q11EdgeS000G001082F03LogH1_exact : hsum (q11EdgeS000G001082F03LogY ^ 2) 1 5 = q11EdgeS000G001082F03LogH1 := by
  have hBridge1 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt2 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge6 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge8 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogH1 = N3.frac (1014332153326953226088682147242185081137248092698142616028372197155566559985419335470841171098027) (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F03LogH2 = N3.frac (2305100570545992890204847770949250462231283855642505334874069938922120416) (11510178947361677556352797149283639869649054915803422921080556474854860205) := rfl
  have hInt19 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11510178947361677556352797149283639869649054915803422921080556474854860205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2457481567063049059225 : Int) * (2305100570545992890204847770949250462231283855642505334874069938922120416 : Int) * (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) = (1132948432468659015156680769493955094578459658569744928722875962091156092874052954954193127520 : Int) * 1320395464129677800848281 * 11510178947361677556352797149283639869649054915803422921080556474854860205 := rfl
  have hBridge23 : ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH2) = N3.frac (1132948432468659015156680769493955094578459658569744928722875962091156092874052954954193127520) (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 + (1132948432468659015156680769493955094578459658569744928722875962091156092874052954954193127520 : Int) * 3) * (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) = (1014332153326953226088682147242185081137248092698142616028372197155566559985419335470841171098027 : Int) * 3 * 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH2)) = N3.frac (1014332153326953226088682147242185081137248092698142616028372197155566559985419335470841171098027) (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1014332153326953226088682147242185081137248092698142616028372197155566559985419335470841171098027 : Int) * 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 = (1014332153326953226088682147242185081137248092698142616028372197155566559985419335470841171098027 : Int) * 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH2)) = q11EdgeS000G001082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 1 4 q11EdgeS000G001082F03LogH2 q11EdgeS000G001082F03LogH1 q11EdgeS000G001082F03LogH2_exact hBridge32
theorem q11EdgeS000G001082F03LogH0_exact : hsum (q11EdgeS000G001082F03LogY ^ 2) 0 6 = q11EdgeS000G001082F03LogH0 := by
  have hBridge1 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt2 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge6 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge8 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F03LogH0 = N3.frac (4015963605777100755046884270553422899290429425619471296741620779535986591250833447530648605788785440900738239475802594476) (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F03LogH1 = N3.frac (1014332153326953226088682147242185081137248092698142616028372197155566559985419335470841171098027) (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521) := rfl
  have hInt19 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2457481567063049059225 : Int) * (1014332153326953226088682147242185081137248092698142616028372197155566559985419335470841171098027 : Int) * (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) = (2492702569680357965393052738910119857500859282510626559376926907370563925544572498263931662776655710825436862603649075 : Int) * 1320395464129677800848281 * 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 := rfl
  have hBridge23 : ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH1) = N3.frac (2492702569680357965393052738910119857500859282510626559376926907370563925544572498263931662776655710825436862603649075) (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 + (2492702569680357965393052738910119857500859282510626559376926907370563925544572498263931662776655710825436862603649075 : Int) * 1) * (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) = (4015963605777100755046884270553422899290429425619471296741620779535986591250833447530648605788785440900738239475802594476 : Int) * 1 * 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH1)) = N3.frac (4015963605777100755046884270553422899290429425619471296741620779535986591250833447530648605788785440900738239475802594476) (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4015963605777100755046884270553422899290429425619471296741620779535986591250833447530648605788785440900738239475802594476 : Int) * 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 = (4015963605777100755046884270553422899290429425619471296741620779535986591250833447530648605788785440900738239475802594476 : Int) * 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F03LogY ^ 2) * q11EdgeS000G001082F03LogH1)) = q11EdgeS000G001082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 0 5 q11EdgeS000G001082F03LogH1 q11EdgeS000G001082F03LogH0 q11EdgeS000G001082F03LogH1_exact hBridge32
theorem q11EdgeS000G001082F03LogP0_exact : (q11EdgeS000G001082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F03LogP0 := by
  have hBridge1 : q11EdgeS000G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082F03LogP1_exact : (q11EdgeS000G001082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F03LogP1 := by
  have hBridge1 : q11EdgeS000G001082F03LogP1 = N3.frac (2457481567063049059225) (1320395464129677800848281) := rfl
  have hBridge2 : q11EdgeS000G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt4 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge8 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge10 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2457481567063049059225 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1 * 1320395464129677800848281 := rfl
  have hBridge15 : (q11EdgeS000G001082F03LogP0 * (q11EdgeS000G001082F03LogY ^ 2)) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2457481567063049059225 : Int) * 1320395464129677800848281 = (2457481567063049059225 : Int) * 1320395464129677800848281 := rfl
  have hBridge19 : (q11EdgeS000G001082F03LogP0 * (q11EdgeS000G001082F03LogY ^ 2)) = q11EdgeS000G001082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 0 q11EdgeS000G001082F03LogP0 q11EdgeS000G001082F03LogP1 q11EdgeS000G001082F03LogP0_exact hBridge19
theorem q11EdgeS000G001082F03LogP2_exact : (q11EdgeS000G001082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F03LogP2 := by
  have hBridge1 : q11EdgeS000G001082F03LogP2 = N3.frac (6039215652454659290728232795019157557600625) (1743444181694227256059947501227614428443180654961) := rfl
  have hBridge2 : q11EdgeS000G001082F03LogP1 = N3.frac (2457481567063049059225) (1320395464129677800848281) := rfl
  have hBridge3 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt4 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge8 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge10 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge9.trans hBridge8
  have hInt11 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1743444181694227256059947501227614428443180654961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2457481567063049059225 : Int) * (2457481567063049059225 : Int) * (1743444181694227256059947501227614428443180654961 : Int) = (6039215652454659290728232795019157557600625 : Int) * 1320395464129677800848281 * 1320395464129677800848281 := rfl
  have hBridge15 : (q11EdgeS000G001082F03LogP1 * (q11EdgeS000G001082F03LogY ^ 2)) = N3.frac (6039215652454659290728232795019157557600625) (1743444181694227256059947501227614428443180654961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1743444181694227256059947501227614428443180654961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1743444181694227256059947501227614428443180654961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6039215652454659290728232795019157557600625 : Int) * 1743444181694227256059947501227614428443180654961 = (6039215652454659290728232795019157557600625 : Int) * 1743444181694227256059947501227614428443180654961 := rfl
  have hBridge19 : (q11EdgeS000G001082F03LogP1 * (q11EdgeS000G001082F03LogY ^ 2)) = q11EdgeS000G001082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 1 q11EdgeS000G001082F03LogP1 q11EdgeS000G001082F03LogP2 q11EdgeS000G001082F03LogP1_exact hBridge19
theorem q11EdgeS000G001082F03LogP3_exact : (q11EdgeS000G001082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F03LogP3 := by
  have hBridge1 : q11EdgeS000G001082F03LogP3 = N3.frac (14841261145425970375574086930492789952545026835038143154522015625) (2302035789472335511270559429856727973929810983160684584216111294970972041) := rfl
  have hBridge2 : q11EdgeS000G001082F03LogP2 = N3.frac (6039215652454659290728232795019157557600625) (1743444181694227256059947501227614428443180654961) := rfl
  have hBridge3 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt4 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge8 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge10 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge9.trans hBridge8
  have hInt11 : (1743444181694227256059947501227614428443180654961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2302035789472335511270559429856727973929810983160684584216111294970972041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6039215652454659290728232795019157557600625 : Int) * (2457481567063049059225 : Int) * (2302035789472335511270559429856727973929810983160684584216111294970972041 : Int) = (14841261145425970375574086930492789952545026835038143154522015625 : Int) * 1743444181694227256059947501227614428443180654961 * 1320395464129677800848281 := rfl
  have hBridge15 : (q11EdgeS000G001082F03LogP2 * (q11EdgeS000G001082F03LogY ^ 2)) = N3.frac (14841261145425970375574086930492789952545026835038143154522015625) (2302035789472335511270559429856727973929810983160684584216111294970972041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2302035789472335511270559429856727973929810983160684584216111294970972041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2302035789472335511270559429856727973929810983160684584216111294970972041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14841261145425970375574086930492789952545026835038143154522015625 : Int) * 2302035789472335511270559429856727973929810983160684584216111294970972041 = (14841261145425970375574086930492789952545026835038143154522015625 : Int) * 2302035789472335511270559429856727973929810983160684584216111294970972041 := rfl
  have hBridge19 : (q11EdgeS000G001082F03LogP2 * (q11EdgeS000G001082F03LogY ^ 2)) = q11EdgeS000G001082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 2 q11EdgeS000G001082F03LogP2 q11EdgeS000G001082F03LogP3 q11EdgeS000G001082F03LogP2_exact hBridge19
theorem q11EdgeS000G001082F03LogP4_exact : (q11EdgeS000G001082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F03LogP4 := by
  have hBridge1 : q11EdgeS000G001082F03LogP4 = N3.frac (36472125696853356113993039018604307635038146556780082880546620287006971264707000390625) (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521) := rfl
  have hBridge2 : q11EdgeS000G001082F03LogP3 = N3.frac (14841261145425970375574086930492789952545026835038143154522015625) (2302035789472335511270559429856727973929810983160684584216111294970972041) := rfl
  have hBridge3 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt4 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge8 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge10 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge9.trans hBridge8
  have hInt11 : (2302035789472335511270559429856727973929810983160684584216111294970972041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14841261145425970375574086930492789952545026835038143154522015625 : Int) * (2457481567063049059225 : Int) * (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) = (36472125696853356113993039018604307635038146556780082880546620287006971264707000390625 : Int) * 2302035789472335511270559429856727973929810983160684584216111294970972041 * 1320395464129677800848281 := rfl
  have hBridge15 : (q11EdgeS000G001082F03LogP3 * (q11EdgeS000G001082F03LogY ^ 2)) = N3.frac (36472125696853356113993039018604307635038146556780082880546620287006971264707000390625) (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36472125696853356113993039018604307635038146556780082880546620287006971264707000390625 : Int) * 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 = (36472125696853356113993039018604307635038146556780082880546620287006971264707000390625 : Int) * 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 := rfl
  have hBridge19 : (q11EdgeS000G001082F03LogP3 * (q11EdgeS000G001082F03LogY ^ 2)) = q11EdgeS000G001082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 3 q11EdgeS000G001082F03LogP3 q11EdgeS000G001082F03LogP4 q11EdgeS000G001082F03LogP3_exact hBridge19
theorem q11EdgeS000G001082F03LogP5_exact : (q11EdgeS000G001082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F03LogP5 := by
  have hBridge1 : q11EdgeS000G001082F03LogP5 = N3.frac (89629576611623685765347195800303019048225327374053212339068239510303873946365220145079121929275613759765625) (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401) := rfl
  have hBridge2 : q11EdgeS000G001082F03LogP4 = N3.frac (36472125696853356113993039018604307635038146556780082880546620287006971264707000390625) (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521) := rfl
  have hBridge3 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt4 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge8 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge10 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge9.trans hBridge8
  have hInt11 : (3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36472125696853356113993039018604307635038146556780082880546620287006971264707000390625 : Int) * (2457481567063049059225 : Int) * (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) = (89629576611623685765347195800303019048225327374053212339068239510303873946365220145079121929275613759765625 : Int) * 3039597614683453701220576399418073378128008899118718613298947963580426211677635847547660933911521 * 1320395464129677800848281 := rfl
  have hBridge15 : (q11EdgeS000G001082F03LogP4 * (q11EdgeS000G001082F03LogY ^ 2)) = N3.frac (89629576611623685765347195800303019048225327374053212339068239510303873946365220145079121929275613759765625) (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89629576611623685765347195800303019048225327374053212339068239510303873946365220145079121929275613759765625 : Int) * 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 = (89629576611623685765347195800303019048225327374053212339068239510303873946365220145079121929275613759765625 : Int) * 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 := rfl
  have hBridge19 : (q11EdgeS000G001082F03LogP4 * (q11EdgeS000G001082F03LogY ^ 2)) = q11EdgeS000G001082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 4 q11EdgeS000G001082F03LogP4 q11EdgeS000G001082F03LogP5 q11EdgeS000G001082F03LogP4_exact hBridge19
theorem q11EdgeS000G001082F03LogP6_exact : (q11EdgeS000G001082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F03LogP6 := by
  have hBridge1 : q11EdgeS000G001082F03LogP6 = N3.frac (220263032386730586193038957621616647126164602405194145197148847264780291006085709102620323136147555128065484111022062812744140625) (5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681) := rfl
  have hBridge2 : q11EdgeS000G001082F03LogP5 = N3.frac (89629576611623685765347195800303019048225327374053212339068239510303873946365220145079121929275613759765625) (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401) := rfl
  have hBridge3 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hInt4 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge8 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge10 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge9.trans hBridge8
  have hInt11 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89629576611623685765347195800303019048225327374053212339068239510303873946365220145079121929275613759765625 : Int) * (2457481567063049059225 : Int) * (5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681 : Int) = (220263032386730586193038957621616647126164602405194145197148847264780291006085709102620323136147555128065484111022062812744140625 : Int) * 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 * 1320395464129677800848281 := rfl
  have hBridge15 : (q11EdgeS000G001082F03LogP5 * (q11EdgeS000G001082F03LogY ^ 2)) = N3.frac (220263032386730586193038957621616647126164602405194145197148847264780291006085709102620323136147555128065484111022062812744140625) (5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220263032386730586193038957621616647126164602405194145197148847264780291006085709102620323136147555128065484111022062812744140625 : Int) * 5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681 = (220263032386730586193038957621616647126164602405194145197148847264780291006085709102620323136147555128065484111022062812744140625 : Int) * 5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681 := rfl
  have hBridge19 : (q11EdgeS000G001082F03LogP5 * (q11EdgeS000G001082F03LogY ^ 2)) = q11EdgeS000G001082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03LogY ^ 2) 5 q11EdgeS000G001082F03LogP5 q11EdgeS000G001082F03LogP6 q11EdgeS000G001082F03LogP5_exact hBridge19
def q11EdgeS000G001082F03LogPositive : QI := ⟨((3905544544359 : Rat) / 1099511627776), ((3905544544361 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082F03LogPositive_exact : logPos q11EdgeS000G001082F03LogArgument q11EdgeS000G001082F03LogK = q11EdgeS000G001082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082F03LogArgument q11EdgeS000G001082F03LogK q11EdgeS000G001082F03LogDown q11EdgeS000G001082F03LogUp q11EdgeS000G001082F03LogY q11EdgeS000G001082F03LogH0 q11EdgeS000G001082F03LogP6 q11EdgeS000G001082F03LogPositive
    q11EdgeS000G001082F03LogDown_exact q11EdgeS000G001082F03LogUp_exact q11EdgeS000G001082F03LogY_exact q11EdgeS000G001082F03LogH0_exact q11EdgeS000G001082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F03LogDown = N3.frac (599328806203) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G001082F03LogUp = N3.frac (1198657612407) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082F03LogY = N3.frac (49572992315) (1149084620091) := rfl
  have hBridge7 : q11EdgeS000G001082F03LogH0 = N3.frac (4015963605777100755046884270553422899290429425619471296741620779535986591250833447530648605788785440900738239475802594476) (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401) := rfl
  have hBridge8 : q11EdgeS000G001082F03LogP6 = N3.frac (220263032386730586193038957621616647126164602405194145197148847264780291006085709102620323136147555128065484111022062812744140625) (5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599328806203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599328806202 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1149084620091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149084620090 rfl
  have hInt15 : (0 : Int) * 1149084620091 ≤ (49572992315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49572992315 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G001082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49572992315 : Int) * (4015963605777100755046884270553422899290429425619471296741620779535986591250833447530648605788785440900738239475802594476 : Int) * (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 : Int) = (199083332966507905332919891408839214183469476869283914707735451444581772554020612731781799061732925174956183423360591644415809451940 : Int) * 1149084620091 * 4013470903207420397081491217814512779432928566336960670182243852628616027325288875032384674126008785189912802613198945401 := rfl
  have hBridge21 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0) = N3.frac (199083332966507905332919891408839214183469476869283914707735451444581772554020612731781799061732925174956183423360591644415809451940) (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (199083332966507905332919891408839214183469476869283914707735451444581772554020612731781799061732925174956183423360591644415809451940 : Int) * (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 : Int) = (398166665933015810665839782817678428366938953738567829415470902889163545108041225463563598123465850349912366846721183288831618903880 : Int) * 1 * 4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) = N3.frac (398166665933015810665839782817678428366938953738567829415470902889163545108041225463563598123465850349912366846721183288831618903880) (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6089423156705304011868489889302163788795469668961506144982609152396313427720691063695193782696447382627874512809465694367397945936135130387893270972463436971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49572992315 : Int) * (220263032386730586193038957621616647126164602405194145197148847264780291006085709102620323136147555128065484111022062812744140625 : Int) * (6089423156705304011868489889302163788795469668961506144982609152396313427720691063695193782696447382627874512809465694367397945936135130387893270972463436971 : Int) = (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875 : Int) * 1149084620091 * 5299368776011519023943982174370466651035462648275006103544910031929351395213278624102361954773298109884635288922380566781462373379448812403705681 := rfl
  have hBridge31 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) = N3.frac (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875) (6089423156705304011868489889302163788795469668961506144982609152396313427720691063695193782696447382627874512809465694367397945936135130387893270972463436971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1149084620091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49572992315 : Int) * (49572992315 : Int) * (1320395464129677800848281 : Int) = (2457481567063049059225 : Int) * 1149084620091 * 1149084620091 := rfl
  have hBridge36 : (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) = N3.frac (2457481567063049059225) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G001082F03LogY ^ 2) = (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogY) := pow_two q11EdgeS000G001082F03LogY
  have hBridge38 : (q11EdgeS000G001082F03LogY ^ 2) = N3.frac (2457481567063049059225) (1320395464129677800848281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320395464129677800848281 - (2457481567063049059225 : Int) * 1) * (1320395464129677800848281 : Int) = (1317937982562614751789056 : Int) * 1 * 1320395464129677800848281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2)) = N3.frac (1317937982562614751789056) (1320395464129677800848281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6089423156705304011868489889302163788795469668961506144982609152396313427720691063695193782696447382627874512809465694367397945936135130387893270972463436971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320395464129677800848281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6078089699746245213036466810651436778114493066230145957349250436926417260363327753637158845639145419237248118824246255426323023607935104083436028118219882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317937982562614751789056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875 : Int) * 1320395464129677800848281 * (6078089699746245213036466810651436778114493066230145957349250436926417260363327753637158845639145419237248118824246255426323023607935104083436028118219882496 : Int) = (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875 : Int) * 6089423156705304011868489889302163788795469668961506144982609152396313427720691063695193782696447382627874512809465694367397945936135130387893270972463436971 * (1317937982562614751789056 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))) = N3.frac (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875) (6078089699746245213036466810651436778114493066230145957349250436926417260363327753637158845639145419237248118824246255426323023607935104083436028118219882496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6078089699746245213036466810651436778114493066230145957349250436926417260363327753637158845639145419237248118824246255426323023607935104083436028118219882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875 : Int) * (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) = (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875 : Int) * 1 * 6078089699746245213036466810651436778114493066230145957349250436926417260363327753637158845639145419237248118824246255426323023607935104083436028118219882496 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2)))) = N3.frac (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875) (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G001082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G001082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G001082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G001082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198657612407 : Int) * 549755813888 - (599328806203 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G001082F03LogUp - q11EdgeS000G001082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198657612406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599328806203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198657612406 : Int) = (1 : Int) * 1099511627776 * (599328806203 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G001082F03LogUp - q11EdgeS000G001082F03LogDown) / q11EdgeS000G001082F03LogDown) = N3.frac (1) (1198657612406) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1013014949957707535506077801775239463019082177705024326224875072821069543393887958939526474273190903206208019804041042571053837267989184013906004686369980416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((398166665933015810665839782817678428366938953738567829415470902889163545108041225463563598123465850349912366846721183288831618903880 : Int) * 3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 - (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875 : Int) * 4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491) * (1013014949957707535506077801775239463019082177705024326224875072821069543393887958939526474273190903206208019804041042571053837267989184013906004686369980416 : Int) = (87459828737240237128235900980222130712921912984682792501737476990392905868189271867246910505647814839217882231536866773344307314691299716436754415148557255 : Int) * 4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 * 3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) = N3.frac (87459828737240237128235900980222130712921912984682792501737476990392905868189271867246910505647814839217882231536866773344307314691299716436754415148557255) (1013014949957707535506077801775239463019082177705024326224875072821069543393887958939526474273190903206208019804041042571053837267989184013906004686369980416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G001082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1013014949957707535506077801775239463019082177705024326224875072821069543393887958939526474273190903206208019804041042571053837267989184013906004686369980416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (96608633991022828627212314775012918760212152262213165876853472978693918551815791982605597903555956192608644466785530335526832320021551514998054951321600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((87459828737240237128235900980222130712921912984682792501737476990392905868189271867246910505647814839217882231536866773344307314691299716436754415148557255 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1013014949957707535506077801775239463019082177705024326224875072821069543393887958939526474273190903206208019804041042571053837267989184013906004686369980416) * (96608633991022828627212314775012918760212152262213165876853472978693918551815791982605597903555956192608644466785530335526832320021551514998054951321600000000000000000000 : Int) = (343160830581525380384707545466467810706180159221135111343817578925989723174077565622760510327319207170126244712148867426631643144054354300411581234230897730765017321861911 : Int) * 1013014949957707535506077801775239463019082177705024326224875072821069543393887958939526474273190903206208019804041042571053837267989184013906004686369980416 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) + ((q11EdgeS000G001082F03LogK : Rat) * L2.lo)) = N3.frac (343160830581525380384707545466467810706180159221135111343817578925989723174077565622760510327319207170126244712148867426631643144054354300411581234230897730765017321861911) (96608633991022828627212314775012918760212152262213165876853472978693918551815791982605597903555956192608644466785530335526832320021551514998054951321600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((398166665933015810665839782817678428366938953738567829415470902889163545108041225463563598123465850349912366846721183288831618903880 : Int) * 3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 + (10919097611785991457322965352672012725861424670457719875941253965368062136208150475575522825191059449069629084652451326611612567264404296875 : Int) * 4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491) * (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) = (262379486211720733222902926512649306784696444298073829228061771886618469487075746337865003933244395668699297076729498459291091248976552372535397774254265515 : Int) * 4611817688058381300352509701190142348460951200064847743187972429131673439474193241843416518589855642392079380076204782198309936651491 * 3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) = N3.frac (262379486211720733222902926512649306784696444298073829228061771886618469487075746337865003933244395668699297076729498459291091248976552372535397774254265515) (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198657612406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((262379486211720733222902926512649306784696444298073829228061771886618469487075746337865003933244395668699297076729498459291091248976552372535397774254265515 : Int) * 1198657612406 + (1 : Int) * 3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248) * (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) = (262379486214256106809504536422884440536777646687094555159240072576053573277625533870702571345686212334331246647473185134089587700476142025577315930367972523 : Int) * 3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 * 1198657612406 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) + ((q11EdgeS000G001082F03LogUp - q11EdgeS000G001082F03LogDown) / q11EdgeS000G001082F03LogDown)) = N3.frac (262379486214256106809504536422884440536777646687094555159240072576053573277625533870702571345686212334331246647473185134089587700476142025577315930367972523) (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G001082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (289825901973068485881636944325038756280636456786639497630560418936081755655447375947816793710667868577825933400356591006580496960064654544994164853964800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((262379486214256106809504536422884440536777646687094555159240072576053573277625533870702571345686212334331246647473185134089587700476142025577315930367972523 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248) * (289825901973068485881636944325038756280636456786639497630560418936081755655447375947816793710667868577825933400356591006580496960064654544994164853964800000000000000000000 : Int) = (1029482491744817935305428031309413165455046660787916553971572849604359456975543743884547198227789214756912175400309254902322849397283651062210472714604289349198184410949307 : Int) * 3039044849873122606518233405325718389057246533115072978674625218463208630181663876818579422819572709618624059412123127713161511803967552041718014059109941248 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) + ((q11EdgeS000G001082F03LogUp - q11EdgeS000G001082F03LogDown) / q11EdgeS000G001082F03LogDown)) + ((q11EdgeS000G001082F03LogK : Rat) * L2.hi)) = N3.frac (1029482491744817935305428031309413165455046660787916553971572849604359456975543743884547198227789214756912175400309254902322849397283651062210472714604289349198184410949307) (289825901973068485881636944325038756280636456786639497630560418936081755655447375947816793710667868577825933400356591006580496960064654544994164853964800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (96608633991022828627212314775012918760212152262213165876853472978693918551815791982605597903555956192608644466785530335526832320021551514998054951321600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905544544359 : Int) * 96608633991022828627212314775012918760212152262213165876853472978693918551815791982605597903555956192608644466785530335526832320021551514998054951321600000000000000000000 ≤ (343160830581525380384707545466467810706180159221135111343817578925989723174077565622760510327319207170126244712148867426631643144054354300411581234230897730765017321861911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42478732614113037214038376967733543245072598621285169738455713601989154358762746756987483852985085236393203451267482551588268362838709980707298512374389317225874704039936 rfl
  have hInt114 : (343160830581525380384707545466467810706180159221135111343817578925989723174077565622760510327319207170126244712148867426631643144054354300411581234230897730765017321861911 : Int) * 1099511627776 < ((3905544544359 : Int)+1) * 96608633991022828627212314775012918760212152262213165876853472978693918551815791982605597903555956192608644466785530335526832320021551514998054951321600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54129901376909791413173937807279375515139553640927996138397759376704764193053045225618114050570870956215441015518047783938563957182841534290756438947210682774125295960063 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) + ((q11EdgeS000G001082F03LogK : Rat) * L2.lo))) = N3.frac (3905544544359) 1099511627776 := root129_rdn_cert (3905544544359 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (289825901973068485881636944325038756280636456786639497630560418936081755655447375947816793710667868577825933400356591006580496960064654544994164853964800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905544544361 : Int)-1) * 289825901973068485881636944325038756280636456786639497630560418936081755655447375947816793710667868577825933400356591006580496960064654544994164853964800000000000000000000 < (1029482491744817935305428031309413165455046660787916553971572849604359456975543743884547198227789214756912175400309254902322849397283651062210472714604289349198184410949307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103465776757781818555785123403766845374654459814230514285967769936464613117972606650207499111799860379865587132403262727771341133389601712314914570067422106700256989151231 rfl
  have hInt118 : (1029482491744817935305428031309413165455046660787916553971572849604359456975543743884547198227789214756912175400309254902322849397283651062210472714604289349198184410949307 : Int) * 1099511627776 ≤ (3905544544361 : Int) * 289825901973068485881636944325038756280636456786639497630560418936081755655447375947816793710667868577825933400356591006580496960064654544994164853964800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186360125215286667325851820921271910905981996972408983344592648999617142537474769297609294598868008197960346267953328278809155826675052832679250283897377893299743010848768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) + ((q11EdgeS000G001082F03LogUp - q11EdgeS000G001082F03LogDown) / q11EdgeS000G001082F03LogDown)) + ((q11EdgeS000G001082F03LogK : Rat) * L2.hi))) = N3.frac (3905544544361) 1099511627776 := root129_rup_cert (3905544544361 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G001082F03LogPositive.lo = N3.frac (3905544544359) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G001082F03LogPositive.hi = N3.frac (3905544544361) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905544544359 : Int) * 1099511627776 = (3905544544359 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) + ((q11EdgeS000G001082F03LogK : Rat) * L2.lo))) = q11EdgeS000G001082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905544544361 : Int) * 1099511627776 = (3905544544361 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F03LogY * q11EdgeS000G001082F03LogP6) / ((1 : Rat) - (q11EdgeS000G001082F03LogY ^ 2))))) + ((q11EdgeS000G001082F03LogUp - q11EdgeS000G001082F03LogDown) / q11EdgeS000G001082F03LogDown)) + ((q11EdgeS000G001082F03LogK : Rat) * L2.hi))) = q11EdgeS000G001082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G001082F03LogValue : QI := ⟨((3905544544359 : Rat) / 1099511627776), ((3905544544361 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082F03LogValue_exact : logI q11EdgeS000G001082F03LogArgument = q11EdgeS000G001082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082F03LogArgument q11EdgeS000G001082F03LogK q11EdgeS000G001082F03LogPositive q11EdgeS000G001082F03LogValue q11EdgeS000G001082F03LogK_exact q11EdgeS000G001082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F03LogArgument = N3.frac (54508781683524356069000681156209997851013401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (54508781683524356069000681156209997851013401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54508781683524356069000681156209997851013400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F03LogPositive.lo = N3.frac (3905544544359) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082F03LogPositive.hi = N3.frac (3905544544361) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G001082F03LogValue.lo = N3.frac (3905544544359) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082F03LogValue.hi = N3.frac (3905544544361) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905544544359 : Int) * 1099511627776 = (3905544544359 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082F03LogPositive.lo = q11EdgeS000G001082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905544544361 : Int) * 1099511627776 = (3905544544361 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G001082F03LogPositive.hi = q11EdgeS000G001082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082F03AtanMagnitude : Rat := ((7383005542319622061701 : Rat) / 3293266175000000000)
def q11EdgeS000G001082F03AtanReduced : Rat := ((3293266175000000000 : Rat) / 7383005542319622061701)
def q11EdgeS000G001082F03AtanRatio : Rat := ((3293266175000000000 : Rat) / 7383005542319622061701)
def q11EdgeS000G001082F03AtanDown : Rat := ((245224281 : Rat) / 549755813888)
def q11EdgeS000G001082F03AtanUp : Rat := ((490448563 : Rat) / 1099511627776)
def q11EdgeS000G001082F03AtanIndex : Nat := 0
theorem q11EdgeS000G001082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082F03AtanArgument = q11EdgeS000G001082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082F03AtanArgument = N3.frac (7383005542319622061701) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (7383005542319622061701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383005542319622061701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082F03AtanMagnitude = N3.frac (7383005542319622061701) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7383005542319622061701 : Int) * 3293266175000000000 = (7383005542319622061701 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082F03AtanArgument = q11EdgeS000G001082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082F03AtanMagnitude = q11EdgeS000G001082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G001082F03AtanMagnitude = N3.frac (7383005542319622061701) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (7383005542319622061701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7379712276144622061700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (7383005542319622061701 : Int) = (3293266175000000000 : Int) * 1 * (7383005542319622061701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082F03AtanMagnitude) = N3.frac (3293266175000000000) (7383005542319622061701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082F03AtanReduced = N3.frac (3293266175000000000) (7383005542319622061701) := rfl
  have hInt14 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 7383005542319622061701 = (3293266175000000000 : Int) * 7383005542319622061701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082F03AtanMagnitude) = q11EdgeS000G001082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082F03AtanIndex_exact : atIdx q11EdgeS000G001082F03AtanReduced = q11EdgeS000G001082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G001082F03AtanReduced = N3.frac (3293266175000000000) (7383005542319622061701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7383005542319622061701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7383005542319622061700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 7383005542319622061701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7356659412919622061700 rfl
  have hBridge13 : q11EdgeS000G001082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082F03AtanIndex]
theorem q11EdgeS000G001082F03AtanRatio_exact : (q11EdgeS000G001082F03AtanReduced - (q11EdgeS000G001082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082F03AtanReduced * ((q11EdgeS000G001082F03AtanIndex : Rat) / 4)) = q11EdgeS000G001082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G001082F03AtanReduced = N3.frac (3293266175000000000) (7383005542319622061701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 7383005542319622061701) * (7383005542319622061701 : Int) = (3293266175000000000 : Int) * 7383005542319622061701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082F03AtanReduced - ((q11EdgeS000G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (7383005542319622061701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7383005542319622061701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082F03AtanReduced * ((q11EdgeS000G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082F03AtanReduced * ((q11EdgeS000G001082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (7383005542319622061701 : Int) = (3293266175000000000 : Int) * 7383005542319622061701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F03AtanReduced - ((q11EdgeS000G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F03AtanReduced * ((q11EdgeS000G001082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (7383005542319622061701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082F03AtanRatio = N3.frac (3293266175000000000) (7383005542319622061701) := rfl
  have hInt35 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7383005542319622061701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 7383005542319622061701 = (3293266175000000000 : Int) * 7383005542319622061701 := rfl
  have hBridge38 : ((q11EdgeS000G001082F03AtanReduced - ((q11EdgeS000G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F03AtanReduced * ((q11EdgeS000G001082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082F03AtanDown_exact : rdn q11EdgeS000G001082F03AtanRatio = q11EdgeS000G001082F03AtanDown := by
  have hBridge1 : q11EdgeS000G001082F03AtanRatio = N3.frac (3293266175000000000) (7383005542319622061701) := rfl
  have hInt2 : 0 < (7383005542319622061701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (490448562 : Int) * 7383005542319622061701 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1305202492255269276038 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((490448562 : Int)+1) * 7383005542319622061701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6077803050064352785662 rfl
  have hBridge5 : (rdn q11EdgeS000G001082F03AtanRatio) = N3.frac (490448562) 1099511627776 := root129_rdn_cert (490448562 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (490448562 : Int) * 549755813888 = (245224281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082F03AtanRatio) = q11EdgeS000G001082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082F03AtanUp_exact : rup q11EdgeS000G001082F03AtanRatio = q11EdgeS000G001082F03AtanUp := by
  have hBridge1 : q11EdgeS000G001082F03AtanRatio = N3.frac (3293266175000000000) (7383005542319622061701) := rfl
  have hInt2 : 0 < (7383005542319622061701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((490448563 : Int)-1) * 7383005542319622061701 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305202492255269276037 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (490448563 : Int) * 7383005542319622061701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6077803050064352785663 rfl
  have hBridge5 : (rup q11EdgeS000G001082F03AtanRatio) = N3.frac (490448563) 1099511627776 := root129_rup_cert (490448563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F03AtanUp = N3.frac (490448563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (490448563 : Int) * 1099511627776 = (490448563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082F03AtanRatio) = q11EdgeS000G001082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082F03AtanH0 : Rat := ((970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G001082F03AtanH1 : Rat := ((3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G001082F03AtanH2 : Rat := ((2125737572698860880469858599092204550841932082042155721920961508842082413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G001082F03AtanH3 : Rat := ((1004782220170598035645342613938321344892586314791 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G001082F03AtanH4 : Rat := ((3324545462725698302739335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G001082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F03AtanP1 : Rat := ((60134947991966961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G001082F03AtanP2 : Rat := ((3616211969996571234970585715575521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G001082F03AtanP3 : Rat := ((217460718743672199606002666938879866501846932361681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G001082F03AtanP4 : Rat := ((13076989011946482617716641081580055892711474597605074147896254421441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G001082F03AtanP5 : Rat := ((786384054124925148263756529394540550187963333321970967229814701800182240346642010801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G001082F03AtanP6 : Rat := ((47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G001082F03AtanH6_exact : hsum (-q11EdgeS000G001082F03AtanDown ^ 2) 6 0 = q11EdgeS000G001082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge8 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (-60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082F03AtanH5_exact : hsum (-q11EdgeS000G001082F03AtanDown ^ 2) 5 1 = q11EdgeS000G001082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge8 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (-60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-60134947991966961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH6)) = q11EdgeS000G001082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F03AtanDown ^ 2) 5 0 q11EdgeS000G001082F03AtanH6 q11EdgeS000G001082F03AtanH5 q11EdgeS000G001082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b87c5587b1077888 : q11EdgeS000G001082F03AtanH4 = N3.frac (3324545462725698302739335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanH4_exact : hsum (-q11EdgeS000G001082F03AtanDown ^ 2) 4 2 = q11EdgeS000G001082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge8 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (-60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F03AtanH4 = N3.frac (3324545462725698302739335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b87c5587b1077888
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-60134947991966961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-60134947991966961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH5) = N3.frac (-60134947991966961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-60134947991966961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324545462725698302739335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH5)) = N3.frac (3324545462725698302739335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324545462725698302739335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324545462725698302739335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH5)) = q11EdgeS000G001082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F03AtanDown ^ 2) 4 1 q11EdgeS000G001082F03AtanH5 q11EdgeS000G001082F03AtanH4 q11EdgeS000G001082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d0cf57d10247730 : q11EdgeS000G001082F03AtanH3 = N3.frac (1004782220170598035645342613938321344892586314791) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanH3_exact : hsum (-q11EdgeS000G001082F03AtanDown ^ 2) 3 3 = q11EdgeS000G001082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge8 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (-60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F03AtanH3 = N3.frac (1004782220170598035645342613938321344892586314791) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d0cf57d10247730
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F03AtanH4 = N3.frac (3324545462725698302739335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b87c5587b1077888
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-60134947991966961 : Int) * (3324545462725698302739335 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-22213485388659955815507731890160123901215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH4) = N3.frac (-22213485388659955815507731890160123901215) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-22213485388659955815507731890160123901215 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004782220170598035645342613938321344892586314791 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH4)) = N3.frac (1004782220170598035645342613938321344892586314791) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004782220170598035645342613938321344892586314791 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004782220170598035645342613938321344892586314791 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH4)) = q11EdgeS000G001082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F03AtanDown ^ 2) 3 2 q11EdgeS000G001082F03AtanH4 q11EdgeS000G001082F03AtanH3 q11EdgeS000G001082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ffdf408d3e86e77 : q11EdgeS000G001082F03AtanH2 = N3.frac (2125737572698860880469858599092204550841932082042155721920961508842082413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanH2_exact : hsum (-q11EdgeS000G001082F03AtanDown ^ 2) 2 4 = q11EdgeS000G001082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge8 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (-60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F03AtanH2 = N3.frac (2125737572698860880469858599092204550841932082042155721920961508842082413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2ffdf408d3e86e77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F03AtanH3 = N3.frac (1004782220170598035645342613938321344892586314791) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d0cf57d10247730
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-60134947991966961 : Int) * (1004782220170598035645342613938321344892586314791 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-60422526553212009241297823857702601896277264667413819190417620151 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH3) = N3.frac (-60422526553212009241297823857702601896277264667413819190417620151) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-60422526553212009241297823857702601896277264667413819190417620151 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125737572698860880469858599092204550841932082042155721920961508842082413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH3)) = N3.frac (2125737572698860880469858599092204550841932082042155721920961508842082413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125737572698860880469858599092204550841932082042155721920961508842082413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125737572698860880469858599092204550841932082042155721920961508842082413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH3)) = q11EdgeS000G001082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F03AtanDown ^ 2) 2 3 q11EdgeS000G001082F03AtanH3 q11EdgeS000G001082F03AtanH2 q11EdgeS000G001082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eb39a7677e328f00 : q11EdgeS000G001082F03AtanH1 = N3.frac (3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanH1_exact : hsum (-q11EdgeS000G001082F03AtanDown ^ 2) 1 5 = q11EdgeS000G001082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge8 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (-60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F03AtanH1 = N3.frac (3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eb39a7677e328f00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F03AtanH2 = N3.frac (2125737572698860880469858599092204550841932082042155721920961508842082413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2ffdf408d3e86e77
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-60134947991966961 : Int) * (2125737572698860880469858599092204550841932082042155721920961508842082413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-127831118378816085881033877715373855419249898220246044895223643885955927399442231135156893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH2) = N3.frac (-127831118378816085881033877715373855419249898220246044895223643885955927399442231135156893) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-127831118378816085881033877715373855419249898220246044895223643885955927399442231135156893 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH2)) = N3.frac (3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH2)) = q11EdgeS000G001082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F03AtanDown ^ 2) 1 4 q11EdgeS000G001082F03AtanH2 q11EdgeS000G001082F03AtanH1 q11EdgeS000G001082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_167fe3e73bcbc137 : q11EdgeS000G001082F03AtanH0 = N3.frac (970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanH0_exact : hsum (-q11EdgeS000G001082F03AtanDown ^ 2) 0 6 = q11EdgeS000G001082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge8 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (-60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F03AtanH0 = N3.frac (970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_167fe3e73bcbc137
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F03AtanH1 = N3.frac (3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eb39a7677e328f00
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-60134947991966961 : Int) * (3212323869747076042153630469692419838730157340325740169065033357342953476607009253856276920586281 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-64390976280198156006881731441194495147192957041137874579088015360039306328781612087798773027822588183506167287347 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH1) = N3.frac (-64390976280198156006881731441194495147192957041137874579088015360039306328781612087798773027822588183506167287347) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-64390976280198156006881731441194495147192957041137874579088015360039306328781612087798773027822588183506167287347 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH1)) = N3.frac (970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F03AtanDown ^ 2)) * q11EdgeS000G001082F03AtanH1)) = q11EdgeS000G001082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F03AtanDown ^ 2) 0 5 q11EdgeS000G001082F03AtanH1 q11EdgeS000G001082F03AtanH0 q11EdgeS000G001082F03AtanH1_exact hBridge33
theorem q11EdgeS000G001082F03AtanP0_exact : (q11EdgeS000G001082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_44bc39505de6a775 : q11EdgeS000G001082F03AtanP1 = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanP1_exact : (q11EdgeS000G001082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G001082F03AtanP1 = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_44bc39505de6a775
  have hBridge2 : q11EdgeS000G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge10 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (60134947991966961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F03AtanP0 * (q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60134947991966961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (60134947991966961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F03AtanP0 * (q11EdgeS000G001082F03AtanDown ^ 2)) = q11EdgeS000G001082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03AtanDown ^ 2) 0 q11EdgeS000G001082F03AtanP0 q11EdgeS000G001082F03AtanP1 q11EdgeS000G001082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc6b90aed88a448f : q11EdgeS000G001082F03AtanP2 = N3.frac (3616211969996571234970585715575521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanP2_exact : (q11EdgeS000G001082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G001082F03AtanP2 = N3.frac (3616211969996571234970585715575521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc6b90aed88a448f
  have hBridge2 : q11EdgeS000G001082F03AtanP1 = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_44bc39505de6a775
  have hBridge3 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge10 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60134947991966961 : Int) * (60134947991966961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3616211969996571234970585715575521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F03AtanP1 * (q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (3616211969996571234970585715575521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3616211969996571234970585715575521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3616211969996571234970585715575521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F03AtanP1 * (q11EdgeS000G001082F03AtanDown ^ 2)) = q11EdgeS000G001082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03AtanDown ^ 2) 1 q11EdgeS000G001082F03AtanP1 q11EdgeS000G001082F03AtanP2 q11EdgeS000G001082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b3071dd2ad2a3e1 : q11EdgeS000G001082F03AtanP3 = N3.frac (217460718743672199606002666938879866501846932361681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanP3_exact : (q11EdgeS000G001082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G001082F03AtanP3 = N3.frac (217460718743672199606002666938879866501846932361681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5b3071dd2ad2a3e1
  have hBridge2 : q11EdgeS000G001082F03AtanP2 = N3.frac (3616211969996571234970585715575521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc6b90aed88a448f
  have hBridge3 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge10 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3616211969996571234970585715575521 : Int) * (60134947991966961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (217460718743672199606002666938879866501846932361681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F03AtanP2 * (q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (217460718743672199606002666938879866501846932361681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217460718743672199606002666938879866501846932361681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (217460718743672199606002666938879866501846932361681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F03AtanP2 * (q11EdgeS000G001082F03AtanDown ^ 2)) = q11EdgeS000G001082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03AtanDown ^ 2) 2 q11EdgeS000G001082F03AtanP2 q11EdgeS000G001082F03AtanP3 q11EdgeS000G001082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9eb5d67b2190b53b : q11EdgeS000G001082F03AtanP4 = N3.frac (13076989011946482617716641081580055892711474597605074147896254421441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanP4_exact : (q11EdgeS000G001082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G001082F03AtanP4 = N3.frac (13076989011946482617716641081580055892711474597605074147896254421441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9eb5d67b2190b53b
  have hBridge2 : q11EdgeS000G001082F03AtanP3 = N3.frac (217460718743672199606002666938879866501846932361681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5b3071dd2ad2a3e1
  have hBridge3 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge10 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217460718743672199606002666938879866501846932361681 : Int) * (60134947991966961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13076989011946482617716641081580055892711474597605074147896254421441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F03AtanP3 * (q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (13076989011946482617716641081580055892711474597605074147896254421441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13076989011946482617716641081580055892711474597605074147896254421441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13076989011946482617716641081580055892711474597605074147896254421441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F03AtanP3 * (q11EdgeS000G001082F03AtanDown ^ 2)) = q11EdgeS000G001082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03AtanDown ^ 2) 3 q11EdgeS000G001082F03AtanP3 q11EdgeS000G001082F03AtanP4 q11EdgeS000G001082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8c96e07ee0aab92e : q11EdgeS000G001082F03AtanP5 = N3.frac (786384054124925148263756529394540550187963333321970967229814701800182240346642010801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanP5_exact : (q11EdgeS000G001082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G001082F03AtanP5 = N3.frac (786384054124925148263756529394540550187963333321970967229814701800182240346642010801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c96e07ee0aab92e
  have hBridge2 : q11EdgeS000G001082F03AtanP4 = N3.frac (13076989011946482617716641081580055892711474597605074147896254421441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9eb5d67b2190b53b
  have hBridge3 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge10 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13076989011946482617716641081580055892711474597605074147896254421441 : Int) * (60134947991966961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (786384054124925148263756529394540550187963333321970967229814701800182240346642010801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F03AtanP4 * (q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (786384054124925148263756529394540550187963333321970967229814701800182240346642010801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (786384054124925148263756529394540550187963333321970967229814701800182240346642010801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (786384054124925148263756529394540550187963333321970967229814701800182240346642010801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F03AtanP4 * (q11EdgeS000G001082F03AtanDown ^ 2)) = q11EdgeS000G001082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03AtanDown ^ 2) 4 q11EdgeS000G001082F03AtanP4 q11EdgeS000G001082F03AtanP5 q11EdgeS000G001082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c89de8b12f11dab7 : q11EdgeS000G001082F03AtanP6 = N3.frac (47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanP6_exact : (q11EdgeS000G001082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G001082F03AtanP6 = N3.frac (47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c89de8b12f11dab7
  have hBridge2 : q11EdgeS000G001082F03AtanP5 = N3.frac (786384054124925148263756529394540550187963333321970967229814701800182240346642010801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c96e07ee0aab92e
  have hBridge3 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (245224281 : Int) * (245224281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60134947991966961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F03AtanDown ^ 2) = (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanDown) := pow_two q11EdgeS000G001082F03AtanDown
  have hBridge10 : (q11EdgeS000G001082F03AtanDown ^ 2) = N3.frac (60134947991966961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (786384054124925148263756529394540550187963333321970967229814701800182240346642010801 : Int) * (60134947991966961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F03AtanP5 * (q11EdgeS000G001082F03AtanDown ^ 2)) = N3.frac (47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F03AtanP5 * (q11EdgeS000G001082F03AtanDown ^ 2)) = q11EdgeS000G001082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F03AtanDown ^ 2) 5 q11EdgeS000G001082F03AtanP5 q11EdgeS000G001082F03AtanP6 q11EdgeS000G001082F03AtanP5_exact hBridge19
def q11EdgeS000G001082F03AtanSeries : QI := ⟨((935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Rat) / (5005 * 2 ^ 507)), ((935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G001082F03AtanShifted : QI := ⟨((935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Rat) / (5005 * 2 ^ 507)), ((935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G001082F03AtanPositive : QI := ⟨((62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G001082F03AtanValue : QI := ⟨((107913648603 : Rat) / 68719476736), ((863309188825 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_61049880d4126059 : q11EdgeS000G001082F03AtanSeries.lo = N3.frac (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a951ce30485ed59 : q11EdgeS000G001082F03AtanSeries.hi = N3.frac (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanSeries_exact : atser q11EdgeS000G001082F03AtanRatio = q11EdgeS000G001082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082F03AtanRatio q11EdgeS000G001082F03AtanDown q11EdgeS000G001082F03AtanUp q11EdgeS000G001082F03AtanH0 q11EdgeS000G001082F03AtanP6 q11EdgeS000G001082F03AtanSeries
    q11EdgeS000G001082F03AtanDown_exact q11EdgeS000G001082F03AtanUp_exact q11EdgeS000G001082F03AtanH0_exact q11EdgeS000G001082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F03AtanDown = N3.frac (245224281) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G001082F03AtanUp = N3.frac (490448563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082F03AtanH0 = N3.frac (970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_167fe3e73bcbc137
  have hBridge7 : q11EdgeS000G001082F03AtanP6 = N3.frac (47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c89de8b12f11dab7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (245224281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245224281 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (245224281 : Int) * (970865368288183687592399541185807202962669628431311564760371370392599224410384940683635432721591293566887130174992658893 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (238079761886270045585774798552019458751141729472605536355347006597509832527194296012372147455276098140799821905315978957314180933 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanH0) = N3.frac (238079761886270045585774798552019458751141729472605536355347006597509832527194296012372147455276098140799821905315978957314180933) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (245224281 : Int) * (47289164196514505518969654591717628982313574648482024584729218805764641951434585150321624556197145761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11596451289181212321959865408072304122212608059713832220214546261335312977762983062020897300545389163493422841 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanP6) = N3.frac (11596451289181212321959865408072304122212608059713832220214546261335312977762983062020897300545389163493422841) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11596451289181212321959865408072304122212608059713832220214546261335312977762983062020897300545389163493422841 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11596451289181212321959865408072304122212608059713832220214546261335312977762983062020897300545389163493422841 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanP6) / (13 : Rat)) = N3.frac (11596451289181212321959865408072304122212608059713832220214546261335312977762983062020897300545389163493422841) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((238079761886270045585774798552019458751141729472605536355347006597509832527194296012372147455276098140799821905315978957314180933 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11596451289181212321959865408072304122212608059713832220214546261335312977762983062020897300545389163493422841 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanH0) - ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanP6) / (13 : Rat))) = N3.frac (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((238079761886270045585774798552019458751141729472605536355347006597509832527194296012372147455276098140799821905315978957314180933 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11596451289181212321959865408072304122212608059713832220214546261335312977762983062020897300545389163493422841 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (935417506634047993651391358004104124853430560564760784247898048000856197461122491411210960553208831095875977800995083153930762291237032022442019691555961 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanH0) + ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanP6) / (13 : Rat))) = N3.frac (935417506634047993651391358004104124853430560564760784247898048000856197461122491411210960553208831095875977800995083153930762291237032022442019691555961) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((490448563 : Int) * 549755813888 - (245224281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G001082F03AtanUp - q11EdgeS000G001082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((935417506634047993651391358004104124853430560564760784247898048000856197461122491411210960553208831095875977800995083153930762291237032022442019691555961 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanH0) + ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F03AtanUp - q11EdgeS000G001082F03AtanDown)) = N3.frac (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082F03AtanSeries.lo = N3.frac (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61049880d4126059
  have hBridge52 : q11EdgeS000G001082F03AtanSeries.hi = N3.frac (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a951ce30485ed59
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanH0) - ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanP6) / (13 : Rat))) = q11EdgeS000G001082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanH0) + ((q11EdgeS000G001082F03AtanDown * q11EdgeS000G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F03AtanUp - q11EdgeS000G001082F03AtanDown)) = q11EdgeS000G001082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85321a6f2ce1795f : q11EdgeS000G001082F03AtanShifted.lo = N3.frac (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8152425b61de38d9 : q11EdgeS000G001082F03AtanShifted.hi = N3.frac (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanShifted_exact : atanS q11EdgeS000G001082F03AtanReduced = q11EdgeS000G001082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082F03AtanReduced q11EdgeS000G001082F03AtanRatio q11EdgeS000G001082F03AtanIndex q11EdgeS000G001082F03AtanSeries q11EdgeS000G001082F03AtanShifted
    q11EdgeS000G001082F03AtanIndex_exact q11EdgeS000G001082F03AtanRatio_exact q11EdgeS000G001082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F03AtanSeries.lo = N3.frac (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61049880d4126059
  have hBridge5 : q11EdgeS000G001082F03AtanSeries.hi = N3.frac (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a951ce30485ed59
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082F03AtanSeries.lo) = N3.frac (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082F03AtanSeries.hi) = N3.frac (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082F03AtanShifted.lo = N3.frac (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85321a6f2ce1795f
  have hBridge17 : q11EdgeS000G001082F03AtanShifted.hi = N3.frac (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8152425b61de38d9
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082F03AtanSeries.lo) = q11EdgeS000G001082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082F03AtanSeries.hi) = q11EdgeS000G001082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b775c3216a990c96 : q11EdgeS000G001082F03AtanPositive.lo = N3.frac (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c80c1e1f41fa0d69 : q11EdgeS000G001082F03AtanPositive.hi = N3.frac (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F03AtanPositive_exact : atanP q11EdgeS000G001082F03AtanMagnitude = q11EdgeS000G001082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082F03AtanMagnitude q11EdgeS000G001082F03AtanReduced q11EdgeS000G001082F03AtanShifted q11EdgeS000G001082F03AtanPositive
    q11EdgeS000G001082F03AtanReduced_exact q11EdgeS000G001082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F03AtanMagnitude = N3.frac (7383005542319622061701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (7383005542319622061701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7379712276144622061700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082F03AtanShifted.lo = N3.frac (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85321a6f2ce1795f
  have hBridge24 : q11EdgeS000G001082F03AtanShifted.hi = N3.frac (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8152425b61de38d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (935417508541317463174284560892885147206311097707306402416621267001110174868957641898628798529543309346947427465903993098100702182804063061850939120020601 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F03AtanShifted.hi) = N3.frac (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (935417506634047993651391358004104124853421631297268114714410138904491981786948387703004980902399265895254749610002205656973006200315612072786129755968391 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F03AtanShifted.lo) = N3.frac (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082F03AtanPositive.lo = N3.frac (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b775c3216a990c96
  have hBridge46 : q11EdgeS000G001082F03AtanPositive.hi = N3.frac (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c80c1e1f41fa0d69
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F03AtanShifted.hi) = q11EdgeS000G001082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F03AtanShifted.lo) = q11EdgeS000G001082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082F03AtanValue_exact : atanI q11EdgeS000G001082F03AtanArgument = q11EdgeS000G001082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082F03AtanArgument q11EdgeS000G001082F03AtanMagnitude q11EdgeS000G001082F03AtanPositive q11EdgeS000G001082F03AtanValue
    q11EdgeS000G001082F03AtanMagnitude_exact q11EdgeS000G001082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F03AtanArgument = N3.frac (7383005542319622061701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (7383005542319622061701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383005542319622061701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F03AtanPositive.lo = N3.frac (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b775c3216a990c96
  have hBridge10 : q11EdgeS000G001082F03AtanPositive.hi = N3.frac (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c80c1e1f41fa0d69
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726618377648 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13862710877621485917108949254615657220240274952957216956518977099827527540489786358167977213098977641763501653188654758187807115363000616892975871801011749133473697234944 rfl
  have hInt13 : (62811403602711495745334267685402073454422033526004155978043051373668119569953489296302642724501482476380292702632604863711909165846108003305935689461065807543141465202219 : Int) * 1099511627776 < ((1726618377648 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26135628947867259345137179731278224022055363329380525405209229192460435474660106579309480824232932286313128849883704019646988707420584325079458895251788250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G001082F03AtanPositive.lo) = N3.frac (1726618377648) 1099511627776 := root129_rdn_cert (1726618377648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726618377650 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13862711097514684566412639644916090876727270357506700846081920049846236764519821475128241687484940150863184908506409725695602336910699625401872842411783023354471207927807 rfl
  have hInt17 : (62811403602747874023685254509401510837318058968190286575960275474352891361921928172730887498256948891359345884044238126033893417299124072154465305350268541556287330443733 : Int) * 1099511627776 ≤ (1726618377650 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26135628727974060695833489340977790365568367924831041515646286242441726250630071462349216349846969777213445594565949052139193485872885316570561924641016976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G001082F03AtanPositive.hi) = N3.frac (1726618377650) 1099511627776 := root129_rup_cert (1726618377650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082F03AtanValue.lo = N3.frac (107913648603) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G001082F03AtanValue.hi = N3.frac (863309188825) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726618377648 : Int) * 68719476736 = (107913648603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082F03AtanPositive.lo) = q11EdgeS000G001082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726618377650 : Int) * 549755813888 = (863309188825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082F03AtanPositive.hi) = q11EdgeS000G001082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082F03 : EV := ⟨⟨((2522122373903 : Rat) / 549755813888), ((5044244747813 : Rat) / 1099511627776)⟩, ⟨((3905544544359 : Rat) / 2199023255552), ((3905544544361 : Rat) / 2199023255552)⟩, ⟨((107913648603 : Rat) / 68719476736), ((863309188825 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G001082F03AtU_exact : edge q11EdgeS000G001082F03U q11EdgeS000G001082Y = q11EdgeS000G001082F03 := by
  refine q11Edge082_exact q11EdgeS000G001082F03U q11EdgeS000G001082Y q11EdgeS000G001082F03LogArgument q11EdgeS000G001082F03AtanArgument q11EdgeS000G001082F03LogValue q11EdgeS000G001082F03AtanValue q11EdgeS000G001082F03
    q11EdgeS000G001082F03LogArgument_exact q11EdgeS000G001082F03AtanArgument_exact q11EdgeS000G001082F03LogValue_exact q11EdgeS000G001082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F03U = N3.frac (7383005542319622061701) (1250001654522545245000) := rfl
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
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (7383005542319622061701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383005542319622061701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082F03LogValue.lo = N3.frac (3905544544359) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082F03LogValue.hi = N3.frac (3905544544361) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905544544359 : Int) * (2199023255552 : Int) = (3905544544359 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.lo) = N3.frac (3905544544359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905544544361 : Int) * (2199023255552 : Int) = (3905544544361 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.hi) = N3.frac (3905544544361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082F03AtanValue.lo = N3.frac (107913648603) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G001082F03AtanValue.hi = N3.frac (863309188825) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905544544359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706521288807 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706521288807) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7383005542319622061701 : Int) * (1706521288807 : Int) * (2748782707773553828841117450240000 : Int) = (12599256133348505421059140994680707 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.lo) - (1 : Rat))) = N3.frac (12599256133348505421059140994680707) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268435811306011116097765376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (107913648603 : Int) * (268435811306011116097765376 : Int) = (1110588652390924698515625 : Int) * 250000330904509049 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082F03AtanValue.lo) = N3.frac (1110588652390924698515625) (268435811306011116097765376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268435811306011116097765376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12599256133348505421059140994680707 : Int) * 268435811306011116097765376 + (1110588652390924698515625 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (12610628561148988489971940994680707 : Int) * 2748782707773553828841117450240000 * 268435811306011116097765376 := rfl
  have hBridge57 : ((q11EdgeS000G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F03AtanValue.lo)) = N3.frac (12610628561148988489971940994680707) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905544544361 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706521288809 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706521288809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7383005542319622061701 : Int) * (1706521288809 : Int) * (2748782707773553828841117450240000 : Int) = (12599256133363271432143780238804109 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.hi) - (1 : Rat))) = N3.frac (12599256133363271432143780238804109) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147486490448088928782123008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (863309188825 : Int) * (2147486490448088928782123008 : Int) = (8884709219137689044921875 : Int) * 250000330904509049 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082F03AtanValue.hi) = N3.frac (8884709219137689044921875) (2147486490448088928782123008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147486490448088928782123008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12599256133363271432143780238804109 : Int) * 2147486490448088928782123008 + (8884709219137689044921875 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (12610628561163767674121280238804109 : Int) * 2748782707773553828841117450240000 * 2147486490448088928782123008 := rfl
  have hBridge77 : ((q11EdgeS000G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F03AtanValue.hi)) = N3.frac (12610628561163767674121280238804109) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5044244747806 : Int) * 2748782707773553828841117450240000 ≤ (12610628561148988489971940994680707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737258345908913598514156779077632 rfl
  have hInt80 : (12610628561148988489971940994680707 : Int) * 1099511627776 < ((5044244747806 : Int)+1) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2011524361864640230326960671162367 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F03AtanValue.lo))) = N3.frac (5044244747806) 1099511627776 := root129_rdn_cert (5044244747806 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5044244747813 : Int)-1) * 2748782707773553828841117450240000 < (12610628561163767674121280238804109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494446920508840806426627312451583 rfl
  have hInt84 : (12610628561163767674121280238804109 : Int) * 1099511627776 ≤ (5044244747813 : Int) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2254335787264713022414490137788416 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F03AtanValue.hi))) = N3.frac (5044244747813) 1099511627776 := root129_rup_cert (5044244747813 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082F03.g.lo = N3.frac (2522122373903) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5044244747806 : Int) * 549755813888 = (2522122373903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F03AtanValue.lo))) = q11EdgeS000G001082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082F03.g.hi = N3.frac (5044244747813) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5044244747813 : Int) * 1099511627776 = (5044244747813 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F03AtanValue.hi))) = q11EdgeS000G001082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082F03.l.lo = N3.frac (3905544544359) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905544544359 : Int) * 2199023255552 = (3905544544359 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.lo) = q11EdgeS000G001082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082F03.l.hi = N3.frac (3905544544361) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905544544361 : Int) * 2199023255552 = (3905544544361 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F03LogValue.hi) = q11EdgeS000G001082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082F03.a.lo = N3.frac (107913648603) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107913648603 : Int) * 68719476736 = (107913648603 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G001082F03AtanValue.lo = q11EdgeS000G001082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082F03.a.hi = N3.frac (863309188825) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (863309188825 : Int) * 549755813888 = (863309188825 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G001082F03AtanValue.hi = q11EdgeS000G001082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082F03_exact : edge (q11EdgeS000G001082X + frequencyEdge 3) q11EdgeS000G001082Y = q11EdgeS000G001082F03 := by
  rw [q11EdgeS000G001082F03U_exact]
  exact q11EdgeS000G001082F03AtU_exact

end Li2Lean.P0.Q11Data
end
