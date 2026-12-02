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
def q11EdgeS000G001082F04U : Rat := ((8633007196842167306701 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082F04LogArgument : Rat := ((74528824106330754653811214813268016199503401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082F04AtanArgument : Rat := ((8633007196842167306701 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082F04U_exact : q11EdgeS000G001082X + frequencyEdge 4 = q11EdgeS000G001082F04U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 2 + (9 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (8633007196842167306701 : Int) * 1250001654522545245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G001082X + frequencyEdge 4) = N3.frac (8633007196842167306701) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082F04U = N3.frac (8633007196842167306701) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8633007196842167306701 : Int) * 1250001654522545245000 = (8633007196842167306701 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X + frequencyEdge 4) = q11EdgeS000G001082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082F04LogArgument_exact : q11EdgeS000G001082F04U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082F04LogArgument := by
  have hBridge1 : q11EdgeS000G001082F04U = N3.frac (8633007196842167306701) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8633007196842167306701 : Int) * (8633007196842167306701 : Int) * (1562504136309100557352723993072110025000000 : Int) = (74528813260728655254680589813268016199503401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082F04U * q11EdgeS000G001082F04U) = N3.frac (74528813260728655254680589813268016199503401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04U ^ 2) = (q11EdgeS000G001082F04U * q11EdgeS000G001082F04U) := pow_two q11EdgeS000G001082F04U
  have hBridge8 : (q11EdgeS000G001082F04U ^ 2) = N3.frac (74528813260728655254680589813268016199503401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74528813260728655254680589813268016199503401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (74528824106330754653811214813268016199503401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082F04U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (74528824106330754653811214813268016199503401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082F04LogArgument = N3.frac (74528824106330754653811214813268016199503401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74528824106330754653811214813268016199503401 : Int) * 1562504136309100557352723993072110025000000 = (74528824106330754653811214813268016199503401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082F04U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082F04AtanArgument_exact : q11EdgeS000G001082F04U / q11EdgeS000G001082Y = q11EdgeS000G001082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G001082F04U = N3.frac (8633007196842167306701) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8633007196842167306701 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (8633007196842167306701 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082F04U / q11EdgeS000G001082Y) = N3.frac (8633007196842167306701) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082F04AtanArgument = N3.frac (8633007196842167306701) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8633007196842167306701 : Int) * 3293266175000000000 = (8633007196842167306701 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082F04U / q11EdgeS000G001082Y) = q11EdgeS000G001082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082F04LogK : Int := 6
def q11EdgeS000G001082F04LogDown : Rat := ((204862729453 : Rat) / 274877906944)
def q11EdgeS000G001082F04LogUp : Rat := ((819450917813 : Rat) / 1099511627776)
def q11EdgeS000G001082F04LogY : Rat := ((-70015177491 : Rat) / 479740636397)
theorem q11EdgeS000G001082F04LogK_exact : logRed q11EdgeS000G001082F04LogArgument = q11EdgeS000G001082F04LogK := by
  have hBridge1 : q11EdgeS000G001082F04LogArgument = N3.frac (74528824106330754653811214813268016199503401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-141557377792750596712981187629726091943399 : Int) * 74528824106330754653811214813268016199503401 + (6752049268420149841889993349456712620640432 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082F04LogArgument.num = (74528824106330754653811214813268016199503401 : Int) ∧ q11EdgeS000G001082F04LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (-141557377792750596712981187629726091943399) (6752049268420149841889993349456712620640432) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74528824106330754653811214813268016199503401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74528824106330754653811214813268016199503401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74528824106330754653811214813268016199503401 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (74528824106330754653811214813268016199503401 : Int) * 1 * (50000132361891217835287167778307520800000000 : Int) = (74528824106330754653811214813268016199503401 : Int) * 1562504136309100557352723993072110025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082F04LogArgument / pow2z (5 : Int)) = N3.frac (74528824106330754653811214813268016199503401) (50000132361891217835287167778307520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50000132361891217835287167778307520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000132361891217835287167778307520799999999 rfl
  have hInt41 : (4 : Int) * 50000132361891217835287167778307520800000000 < (74528824106330754653811214813268016199503401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23585942871427392620284973326573965398510202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G001082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G001082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74528824106330754653811214813268016199503401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G001082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G001082F04LogDown_exact : rdn (q11EdgeS000G001082F04LogArgument / pow2z q11EdgeS000G001082F04LogK) = q11EdgeS000G001082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogArgument = N3.frac (74528824106330754653811214813268016199503401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100000264723782435670574335556615041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74528824106330754653811214813268016199503401 : Int) * 1 * (100000264723782435670574335556615041600000000 : Int) = (74528824106330754653811214813268016199503401 : Int) * 1562504136309100557352723993072110025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F04LogArgument / pow2z q11EdgeS000G001082F04LogK) = N3.frac (74528824106330754653811214813268016199503401) (100000264723782435670574335556615041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000264723782435670574335556615041600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819450917812 : Int) * 100000264723782435670574335556615041600000000 ≤ (74528824106330754653811214813268016199503401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36432981605469208500058646589760617158066176 rfl
  have hInt18 : (74528824106330754653811214813268016199503401 : Int) * 1099511627776 < ((819450917812 : Int)+1) * 100000264723782435670574335556615041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63567283118313227170515688966854424441933823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082F04LogArgument / pow2z q11EdgeS000G001082F04LogK)) = N3.frac (819450917812) 1099511627776 := root129_rdn_cert (819450917812 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F04LogDown = N3.frac (204862729453) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819450917812 : Int) * 274877906944 = (204862729453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082F04LogArgument / pow2z q11EdgeS000G001082F04LogK)) = q11EdgeS000G001082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F04LogUp_exact : rup (q11EdgeS000G001082F04LogArgument / pow2z q11EdgeS000G001082F04LogK) = q11EdgeS000G001082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogArgument = N3.frac (74528824106330754653811214813268016199503401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100000264723782435670574335556615041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74528824106330754653811214813268016199503401 : Int) * 1 * (100000264723782435670574335556615041600000000 : Int) = (74528824106330754653811214813268016199503401 : Int) * 1562504136309100557352723993072110025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F04LogArgument / pow2z q11EdgeS000G001082F04LogK) = N3.frac (74528824106330754653811214813268016199503401) (100000264723782435670574335556615041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000264723782435670574335556615041600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819450917813 : Int)-1) * 100000264723782435670574335556615041600000000 < (74528824106330754653811214813268016199503401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36432981605469208500058646589760617158066175 rfl
  have hInt18 : (74528824106330754653811214813268016199503401 : Int) * 1099511627776 ≤ (819450917813 : Int) * 100000264723782435670574335556615041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63567283118313227170515688966854424441933824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082F04LogArgument / pow2z q11EdgeS000G001082F04LogK)) = N3.frac (819450917813) 1099511627776 := root129_rup_cert (819450917813 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F04LogUp = N3.frac (819450917813) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819450917813 : Int) * 1099511627776 = (819450917813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082F04LogArgument / pow2z q11EdgeS000G001082F04LogK)) = q11EdgeS000G001082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F04LogY_exact : logCoordinate q11EdgeS000G001082F04LogDown = q11EdgeS000G001082F04LogY := by
  have hBridge1 : q11EdgeS000G001082F04LogDown = N3.frac (204862729453) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204862729453 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70015177491 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082F04LogDown - (1 : Rat)) = N3.frac (-70015177491) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204862729453 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479740636397 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082F04LogDown + (1 : Rat)) = N3.frac (479740636397) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70015177491 : Int) * 274877906944 * (479740636397 : Int) = (-70015177491 : Int) * 274877906944 * (479740636397 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082F04LogDown - (1 : Rat)) / (q11EdgeS000G001082F04LogDown + (1 : Rat))) = N3.frac (-70015177491) (479740636397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082F04LogDown = ((q11EdgeS000G001082F04LogDown - (1 : Rat)) / (q11EdgeS000G001082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082F04LogDown = N3.frac (-70015177491) (479740636397) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt23 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70015177491 : Int) * 479740636397 = (-70015177491 : Int) * 479740636397 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082F04LogDown = q11EdgeS000G001082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082F04LogH0 : Rat := ((35771736889953433097853431322313258813862271575953930540488990412154834412663715462547146990690321175766099412758400564 : Rat) / 35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695)
def q11EdgeS000G001082F04LogH1 : Rat := ((156319993851070773619752157644648591643186594898904555974204179660565588314759620749283356985847 : Rat) / 462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565)
def q11EdgeS000G001082F04LogH2 : Rat := ((136175509281947635359507372886583522347638537479559812474437468015754144 : Rat) / 670504552545412224848027751825896374992176772662738190286830378019124095)
def q11EdgeS000G001082F04LogH3 : Rat := ((592485551704187728077083966814780659188501983655 : Rat) / 4078652947715581295701579243221841868740035383837)
def q11EdgeS000G001082F04LogH4 : Rat := ((2575780986028450270053428 : Rat) / 22784956742849257553019291)
def q11EdgeS000G001082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F04LogP1 : Rat := ((4902125079096233055081 : Rat) / 230151078210598561141609)
def q11EdgeS000G001082F04LogP2 : Rat := ((24030830291104249186491977753688222779916561 : Rat) / 52969518801501055788332197963920024269351108881)
def q11EdgeS000G001082F04LogP3 : Rat := ((117802135841527570755613670654941953572703376599214028355297096441 : Rat) / 12190991864462040451782322760470843181675941321140694368851461418529529)
def q11EdgeS000G001082F04LogP4 : Rat := ((577480804479853533698137921956542401056096494618008528867465869011330945158926122066721 : Rat) / 2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161)
def q11EdgeS000G001082F04LogP5 : Rat := ((2830883134337358299854143459487296648614745536280071460934525738470004982953800325550087053199615491550059401 : Rat) / 645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049)
def q11EdgeS000G001082F04LogP6 : Rat := ((13877343208825714700918359618522393684889911613007772186100946400267534871317588264428383746929979553299362348468175435405254866481 : Rat) / 148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841)
theorem q11EdgeS000G001082F04LogH6_exact : hsum (q11EdgeS000G001082F04LogY ^ 2) 6 0 = q11EdgeS000G001082F04LogH6 := by
  have hBridge1 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt2 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge6 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge8 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082F04LogH5_exact : hsum (q11EdgeS000G001082F04LogY ^ 2) 5 1 = q11EdgeS000G001082F04LogH5 := by
  have hBridge1 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt2 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge6 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge8 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902125079096233055081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230151078210598561141609 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH6)) = q11EdgeS000G001082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 5 0 q11EdgeS000G001082F04LogH6 q11EdgeS000G001082F04LogH5 q11EdgeS000G001082F04LogH6_exact hBridge32
theorem q11EdgeS000G001082F04LogH4_exact : hsum (q11EdgeS000G001082F04LogY ^ 2) 4 2 = q11EdgeS000G001082F04LogH4 := by
  have hBridge1 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt2 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge6 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge8 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogH4 = N3.frac (2575780986028450270053428) (22784956742849257553019291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2531661860316584172557699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902125079096233055081 : Int) * (1 : Int) * (2531661860316584172557699 : Int) = (4902125079096233055081 : Int) * 230151078210598561141609 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH5) = N3.frac (4902125079096233055081) (2531661860316584172557699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2531661860316584172557699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22784956742849257553019291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2531661860316584172557699 + (4902125079096233055081 : Int) * 9) * (22784956742849257553019291 : Int) = (2575780986028450270053428 : Int) * 9 * 2531661860316584172557699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH5)) = N3.frac (2575780986028450270053428) (22784956742849257553019291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22784956742849257553019291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22784956742849257553019291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2575780986028450270053428 : Int) * 22784956742849257553019291 = (2575780986028450270053428 : Int) * 22784956742849257553019291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH5)) = q11EdgeS000G001082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 4 1 q11EdgeS000G001082F04LogH5 q11EdgeS000G001082F04LogH4 q11EdgeS000G001082F04LogH5_exact hBridge32
theorem q11EdgeS000G001082F04LogH3_exact : hsum (q11EdgeS000G001082F04LogY ^ 2) 3 3 = q11EdgeS000G001082F04LogH3 := by
  have hBridge1 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt2 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge6 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge8 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogH3 = N3.frac (592485551704187728077083966814780659188501983655) (4078652947715581295701579243221841868740035383837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F04LogH4 = N3.frac (2575780986028450270053428) (22784956742849257553019291) := rfl
  have hInt19 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22784956742849257553019291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (582664706816511613671654177603120266962862197691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902125079096233055081 : Int) * (2575780986028450270053428 : Int) * (582664706816511613671654177603120266962862197691 : Int) = (1402977841096587772204255601665770317948540852 : Int) * 230151078210598561141609 * 22784956742849257553019291 := rfl
  have hBridge23 : ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH4) = N3.frac (1402977841096587772204255601665770317948540852) (582664706816511613671654177603120266962862197691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (582664706816511613671654177603120266962862197691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4078652947715581295701579243221841868740035383837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 582664706816511613671654177603120266962862197691 + (1402977841096587772204255601665770317948540852 : Int) * 7) * (4078652947715581295701579243221841868740035383837 : Int) = (592485551704187728077083966814780659188501983655 : Int) * 7 * 582664706816511613671654177603120266962862197691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH4)) = N3.frac (592485551704187728077083966814780659188501983655) (4078652947715581295701579243221841868740035383837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4078652947715581295701579243221841868740035383837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4078652947715581295701579243221841868740035383837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592485551704187728077083966814780659188501983655 : Int) * 4078652947715581295701579243221841868740035383837 = (592485551704187728077083966814780659188501983655 : Int) * 4078652947715581295701579243221841868740035383837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH4)) = q11EdgeS000G001082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 3 2 q11EdgeS000G001082F04LogH4 q11EdgeS000G001082F04LogH3 q11EdgeS000G001082F04LogH4_exact hBridge32
theorem q11EdgeS000G001082F04LogH2_exact : hsum (q11EdgeS000G001082F04LogY ^ 2) 2 4 = q11EdgeS000G001082F04LogH2 := by
  have hBridge1 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt2 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge6 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge8 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogH2 = N3.frac (136175509281947635359507372886583522347638537479559812474437468015754144) (670504552545412224848027751825896374992176772662738190286830378019124095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F04LogH3 = N3.frac (592485551704187728077083966814780659188501983655) (4078652947715581295701579243221841868740035383837) := rfl
  have hInt19 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4078652947715581295701579243221841868740035383837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134100910509082444969605550365179274998435354532547638057366075603824819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902125079096233055081 : Int) * (592485551704187728077083966814780659188501983655 : Int) * (134100910509082444969605550365179274998435354532547638057366075603824819 : Int) = (414919754573038077980364504280849469840636589402434883414278482385865 : Int) * 230151078210598561141609 * 4078652947715581295701579243221841868740035383837 := rfl
  have hBridge23 : ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH3) = N3.frac (414919754573038077980364504280849469840636589402434883414278482385865) (134100910509082444969605550365179274998435354532547638057366075603824819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134100910509082444969605550365179274998435354532547638057366075603824819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (670504552545412224848027751825896374992176772662738190286830378019124095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134100910509082444969605550365179274998435354532547638057366075603824819 + (414919754573038077980364504280849469840636589402434883414278482385865 : Int) * 5) * (670504552545412224848027751825896374992176772662738190286830378019124095 : Int) = (136175509281947635359507372886583522347638537479559812474437468015754144 : Int) * 5 * 134100910509082444969605550365179274998435354532547638057366075603824819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH3)) = N3.frac (136175509281947635359507372886583522347638537479559812474437468015754144) (670504552545412224848027751825896374992176772662738190286830378019124095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (670504552545412224848027751825896374992176772662738190286830378019124095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (670504552545412224848027751825896374992176772662738190286830378019124095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136175509281947635359507372886583522347638537479559812474437468015754144 : Int) * 670504552545412224848027751825896374992176772662738190286830378019124095 = (136175509281947635359507372886583522347638537479559812474437468015754144 : Int) * 670504552545412224848027751825896374992176772662738190286830378019124095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH3)) = q11EdgeS000G001082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 2 3 q11EdgeS000G001082F04LogH3 q11EdgeS000G001082F04LogH2 q11EdgeS000G001082F04LogH3_exact hBridge32
theorem q11EdgeS000G001082F04LogH1_exact : hsum (q11EdgeS000G001082F04LogY ^ 2) 1 5 = q11EdgeS000G001082F04LogH1 := by
  have hBridge1 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt2 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge6 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge8 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogH1 = N3.frac (156319993851070773619752157644648591643186594898904555974204179660565588314759620749283356985847) (462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F04LogH2 = N3.frac (136175509281947635359507372886583522347638537479559812474437468015754144) (670504552545412224848027751825896374992176772662738190286830378019124095) := rfl
  have hInt19 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (670504552545412224848027751825896374992176772662738190286830378019124095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154317345713441561508114154142852886991844986811672299272947102498397262330265737888337438968855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902125079096233055081 : Int) * (136175509281947635359507372886583522347638537479559812474437468015754144 : Int) * (154317345713441561508114154142852886991844986811672299272947102498397262330265737888337438968855 : Int) = (667549379209737370546001167265234883780536029077418900419025720722775328164627620315306005664 : Int) * 230151078210598561141609 * 670504552545412224848027751825896374992176772662738190286830378019124095 := rfl
  have hBridge23 : ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH2) = N3.frac (667549379209737370546001167265234883780536029077418900419025720722775328164627620315306005664) (154317345713441561508114154142852886991844986811672299272947102498397262330265737888337438968855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154317345713441561508114154142852886991844986811672299272947102498397262330265737888337438968855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154317345713441561508114154142852886991844986811672299272947102498397262330265737888337438968855 + (667549379209737370546001167265234883780536029077418900419025720722775328164627620315306005664 : Int) * 3) * (462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565 : Int) = (156319993851070773619752157644648591643186594898904555974204179660565588314759620749283356985847 : Int) * 3 * 154317345713441561508114154142852886991844986811672299272947102498397262330265737888337438968855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH2)) = N3.frac (156319993851070773619752157644648591643186594898904555974204179660565588314759620749283356985847) (462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156319993851070773619752157644648591643186594898904555974204179660565588314759620749283356985847 : Int) * 462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565 = (156319993851070773619752157644648591643186594898904555974204179660565588314759620749283356985847 : Int) * 462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH2)) = q11EdgeS000G001082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 1 4 q11EdgeS000G001082F04LogH2 q11EdgeS000G001082F04LogH1 q11EdgeS000G001082F04LogH2_exact hBridge32
theorem q11EdgeS000G001082F04LogH0_exact : hsum (q11EdgeS000G001082F04LogY ^ 2) 0 6 = q11EdgeS000G001082F04LogH0 := by
  have hBridge1 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt2 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge6 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge8 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F04LogH0 = N3.frac (35771736889953433097853431322313258813862271575953930540488990412154834412663715462547146990690321175766099412758400564) (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F04LogH1 = N3.frac (156319993851070773619752157644648591643186594898904555974204179660565588314759620749283356985847) (462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565) := rfl
  have hInt19 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902125079096233055081 : Int) * (156319993851070773619752157644648591643186594898904555974204179660565588314759620749283356985847 : Int) * (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 : Int) = (255433387407167660314616778940924107457426963158340448451257567314102572079529370291832716035490294180336200162812869 : Int) * 230151078210598561141609 * 462952037140324684524342462428558660975534960435016897818841307495191786990797213665012316906565 := rfl
  have hBridge23 : ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH1) = N3.frac (255433387407167660314616778940924107457426963158340448451257567314102572079529370291832716035490294180336200162812869) (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 + (255433387407167660314616778940924107457426963158340448451257567314102572079529370291832716035490294180336200162812869 : Int) * 1) * (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 : Int) = (35771736889953433097853431322313258813862271575953930540488990412154834412663715462547146990690321175766099412758400564 : Int) * 1 * 35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH1)) = N3.frac (35771736889953433097853431322313258813862271575953930540488990412154834412663715462547146990690321175766099412758400564) (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35771736889953433097853431322313258813862271575953930540488990412154834412663715462547146990690321175766099412758400564 : Int) * 35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 = (35771736889953433097853431322313258813862271575953930540488990412154834412663715462547146990690321175766099412758400564 : Int) * 35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F04LogY ^ 2) * q11EdgeS000G001082F04LogH1)) = q11EdgeS000G001082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 0 5 q11EdgeS000G001082F04LogH1 q11EdgeS000G001082F04LogH0 q11EdgeS000G001082F04LogH1_exact hBridge32
theorem q11EdgeS000G001082F04LogP0_exact : (q11EdgeS000G001082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F04LogP0 := by
  have hBridge1 : q11EdgeS000G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082F04LogP1_exact : (q11EdgeS000G001082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F04LogP1 := by
  have hBridge1 : q11EdgeS000G001082F04LogP1 = N3.frac (4902125079096233055081) (230151078210598561141609) := rfl
  have hBridge2 : q11EdgeS000G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt4 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge8 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge10 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4902125079096233055081 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 1 * 230151078210598561141609 := rfl
  have hBridge15 : (q11EdgeS000G001082F04LogP0 * (q11EdgeS000G001082F04LogY ^ 2)) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4902125079096233055081 : Int) * 230151078210598561141609 = (4902125079096233055081 : Int) * 230151078210598561141609 := rfl
  have hBridge19 : (q11EdgeS000G001082F04LogP0 * (q11EdgeS000G001082F04LogY ^ 2)) = q11EdgeS000G001082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 0 q11EdgeS000G001082F04LogP0 q11EdgeS000G001082F04LogP1 q11EdgeS000G001082F04LogP0_exact hBridge19
theorem q11EdgeS000G001082F04LogP2_exact : (q11EdgeS000G001082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F04LogP2 := by
  have hBridge1 : q11EdgeS000G001082F04LogP2 = N3.frac (24030830291104249186491977753688222779916561) (52969518801501055788332197963920024269351108881) := rfl
  have hBridge2 : q11EdgeS000G001082F04LogP1 = N3.frac (4902125079096233055081) (230151078210598561141609) := rfl
  have hBridge3 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt4 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge8 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge10 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge9.trans hBridge8
  have hInt11 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52969518801501055788332197963920024269351108881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4902125079096233055081 : Int) * (4902125079096233055081 : Int) * (52969518801501055788332197963920024269351108881 : Int) = (24030830291104249186491977753688222779916561 : Int) * 230151078210598561141609 * 230151078210598561141609 := rfl
  have hBridge15 : (q11EdgeS000G001082F04LogP1 * (q11EdgeS000G001082F04LogY ^ 2)) = N3.frac (24030830291104249186491977753688222779916561) (52969518801501055788332197963920024269351108881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52969518801501055788332197963920024269351108881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52969518801501055788332197963920024269351108881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24030830291104249186491977753688222779916561 : Int) * 52969518801501055788332197963920024269351108881 = (24030830291104249186491977753688222779916561 : Int) * 52969518801501055788332197963920024269351108881 := rfl
  have hBridge19 : (q11EdgeS000G001082F04LogP1 * (q11EdgeS000G001082F04LogY ^ 2)) = q11EdgeS000G001082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 1 q11EdgeS000G001082F04LogP1 q11EdgeS000G001082F04LogP2 q11EdgeS000G001082F04LogP1_exact hBridge19
theorem q11EdgeS000G001082F04LogP3_exact : (q11EdgeS000G001082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F04LogP3 := by
  have hBridge1 : q11EdgeS000G001082F04LogP3 = N3.frac (117802135841527570755613670654941953572703376599214028355297096441) (12190991864462040451782322760470843181675941321140694368851461418529529) := rfl
  have hBridge2 : q11EdgeS000G001082F04LogP2 = N3.frac (24030830291104249186491977753688222779916561) (52969518801501055788332197963920024269351108881) := rfl
  have hBridge3 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt4 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge8 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge10 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge9.trans hBridge8
  have hInt11 : (52969518801501055788332197963920024269351108881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12190991864462040451782322760470843181675941321140694368851461418529529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24030830291104249186491977753688222779916561 : Int) * (4902125079096233055081 : Int) * (12190991864462040451782322760470843181675941321140694368851461418529529 : Int) = (117802135841527570755613670654941953572703376599214028355297096441 : Int) * 52969518801501055788332197963920024269351108881 * 230151078210598561141609 := rfl
  have hBridge15 : (q11EdgeS000G001082F04LogP2 * (q11EdgeS000G001082F04LogY ^ 2)) = N3.frac (117802135841527570755613670654941953572703376599214028355297096441) (12190991864462040451782322760470843181675941321140694368851461418529529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12190991864462040451782322760470843181675941321140694368851461418529529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12190991864462040451782322760470843181675941321140694368851461418529529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117802135841527570755613670654941953572703376599214028355297096441 : Int) * 12190991864462040451782322760470843181675941321140694368851461418529529 = (117802135841527570755613670654941953572703376599214028355297096441 : Int) * 12190991864462040451782322760470843181675941321140694368851461418529529 := rfl
  have hBridge19 : (q11EdgeS000G001082F04LogP2 * (q11EdgeS000G001082F04LogY ^ 2)) = q11EdgeS000G001082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 2 q11EdgeS000G001082F04LogP2 q11EdgeS000G001082F04LogP3 q11EdgeS000G001082F04LogP2_exact hBridge19
theorem q11EdgeS000G001082F04LogP4_exact : (q11EdgeS000G001082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F04LogP4 := by
  have hBridge1 : q11EdgeS000G001082F04LogP4 = N3.frac (577480804479853533698137921956542401056096494618008528867465869011330945158926122066721) (2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161) := rfl
  have hBridge2 : q11EdgeS000G001082F04LogP3 = N3.frac (117802135841527570755613670654941953572703376599214028355297096441) (12190991864462040451782322760470843181675941321140694368851461418529529) := rfl
  have hBridge3 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt4 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge8 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge10 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge9.trans hBridge8
  have hInt11 : (12190991864462040451782322760470843181675941321140694368851461418529529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117802135841527570755613670654941953572703376599214028355297096441 : Int) * (4902125079096233055081 : Int) * (2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161 : Int) = (577480804479853533698137921956542401056096494618008528867465869011330945158926122066721 : Int) * 12190991864462040451782322760470843181675941321140694368851461418529529 * 230151078210598561141609 := rfl
  have hBridge15 : (q11EdgeS000G001082F04LogP3 * (q11EdgeS000G001082F04LogY ^ 2)) = N3.frac (577480804479853533698137921956542401056096494618008528867465869011330945158926122066721) (2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (577480804479853533698137921956542401056096494618008528867465869011330945158926122066721 : Int) * 2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161 = (577480804479853533698137921956542401056096494618008528867465869011330945158926122066721 : Int) * 2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161 := rfl
  have hBridge19 : (q11EdgeS000G001082F04LogP3 * (q11EdgeS000G001082F04LogY ^ 2)) = q11EdgeS000G001082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 3 q11EdgeS000G001082F04LogP3 q11EdgeS000G001082F04LogP4 q11EdgeS000G001082F04LogP3_exact hBridge19
theorem q11EdgeS000G001082F04LogP5_exact : (q11EdgeS000G001082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F04LogP5 := by
  have hBridge1 : q11EdgeS000G001082F04LogP5 = N3.frac (2830883134337358299854143459487296648614745536280071460934525738470004982953800325550087053199615491550059401) (645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049) := rfl
  have hBridge2 : q11EdgeS000G001082F04LogP4 = N3.frac (577480804479853533698137921956542401056096494618008528867465869011330945158926122066721) (2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161) := rfl
  have hBridge3 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt4 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge8 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge10 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge9.trans hBridge8
  have hInt11 : (2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (577480804479853533698137921956542401056096494618008528867465869011330945158926122066721 : Int) * (4902125079096233055081 : Int) * (645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049 : Int) = (2830883134337358299854143459487296648614745536280071460934525738470004982953800325550087053199615491550059401 : Int) * 2805769922062573845602075529870052490760817942030405441326310954516313860550286143424317072161 * 230151078210598561141609 := rfl
  have hBridge15 : (q11EdgeS000G001082F04LogP4 * (q11EdgeS000G001082F04LogY ^ 2)) = N3.frac (2830883134337358299854143459487296648614745536280071460934525738470004982953800325550087053199615491550059401) (645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2830883134337358299854143459487296648614745536280071460934525738470004982953800325550087053199615491550059401 : Int) * 645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049 = (2830883134337358299854143459487296648614745536280071460934525738470004982953800325550087053199615491550059401 : Int) * 645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049 := rfl
  have hBridge19 : (q11EdgeS000G001082F04LogP4 * (q11EdgeS000G001082F04LogY ^ 2)) = q11EdgeS000G001082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 4 q11EdgeS000G001082F04LogP4 q11EdgeS000G001082F04LogP5 q11EdgeS000G001082F04LogP4_exact hBridge19
theorem q11EdgeS000G001082F04LogP6_exact : (q11EdgeS000G001082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F04LogP6 := by
  have hBridge1 : q11EdgeS000G001082F04LogP6 = N3.frac (13877343208825714700918359618522393684889911613007772186100946400267534871317588264428383746929979553299362348468175435405254866481) (148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841) := rfl
  have hBridge2 : q11EdgeS000G001082F04LogP5 = N3.frac (2830883134337358299854143459487296648614745536280071460934525738470004982953800325550087053199615491550059401) (645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049) := rfl
  have hBridge3 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hInt4 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge8 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge10 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge9.trans hBridge8
  have hInt11 : (645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2830883134337358299854143459487296648614745536280071460934525738470004982953800325550087053199615491550059401 : Int) * (4902125079096233055081 : Int) * (148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841 : Int) = (13877343208825714700918359618522393684889911613007772186100946400267534871317588264428383746929979553299362348468175435405254866481 : Int) * 645750972773568462500705718970406085570997174778101638037049688088013306192439747131914804993724197847013876592647049 * 230151078210598561141609 := rfl
  have hBridge15 : (q11EdgeS000G001082F04LogP5 * (q11EdgeS000G001082F04LogY ^ 2)) = N3.frac (13877343208825714700918359618522393684889911613007772186100946400267534871317588264428383746929979553299362348468175435405254866481) (148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13877343208825714700918359618522393684889911613007772186100946400267534871317588264428383746929979553299362348468175435405254866481 : Int) * 148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841 = (13877343208825714700918359618522393684889911613007772186100946400267534871317588264428383746929979553299362348468175435405254866481 : Int) * 148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841 := rfl
  have hBridge19 : (q11EdgeS000G001082F04LogP5 * (q11EdgeS000G001082F04LogY ^ 2)) = q11EdgeS000G001082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04LogY ^ 2) 5 q11EdgeS000G001082F04LogP5 q11EdgeS000G001082F04LogP6 q11EdgeS000G001082F04LogP5_exact hBridge19
def q11EdgeS000G001082F04LogPositive : QI := ⟨((4249498313615 : Rat) / 1099511627776), ((2124749156839 : Rat) / 549755813888)⟩
theorem q11EdgeS000G001082F04LogPositive_exact : logPos q11EdgeS000G001082F04LogArgument q11EdgeS000G001082F04LogK = q11EdgeS000G001082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082F04LogArgument q11EdgeS000G001082F04LogK q11EdgeS000G001082F04LogDown q11EdgeS000G001082F04LogUp q11EdgeS000G001082F04LogY q11EdgeS000G001082F04LogH0 q11EdgeS000G001082F04LogP6 q11EdgeS000G001082F04LogPositive
    q11EdgeS000G001082F04LogDown_exact q11EdgeS000G001082F04LogUp_exact q11EdgeS000G001082F04LogY_exact q11EdgeS000G001082F04LogH0_exact q11EdgeS000G001082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F04LogDown = N3.frac (204862729453) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G001082F04LogUp = N3.frac (819450917813) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082F04LogY = N3.frac (-70015177491) (479740636397) := rfl
  have hBridge7 : q11EdgeS000G001082F04LogH0 = N3.frac (35771736889953433097853431322313258813862271575953930540488990412154834412663715462547146990690321175766099412758400564) (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695) := rfl
  have hBridge8 : q11EdgeS000G001082F04LogP6 = N3.frac (13877343208825714700918359618522393684889911613007772186100946400267534871317588264428383746929979553299362348468175435405254866481) (148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204862729453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204862729452 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479740636397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479740636396 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70015177491 : Int) * 1 < (0 : Int) * 479740636397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70015177490 rfl
  have hBridge16 : q11EdgeS000G001082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082F04LogY) = N3.frac (70015177491) (479740636397) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70015177491) (479740636397))
  have hInt18 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70015177491 : Int) * (35771736889953433097853431322313258813862271575953930540488990412154834412663715462547146990690321175766099412758400564 : Int) * (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 : Int) = (-2504564507511441953071001965135141644555187075618858734431422225638417975176364776205759659508849361737059258285030285389734504924 : Int) * 479740636397 * 35516303502546265437538814543372334706404844612795590092037732844840731840584186092255314274654830881585763212595587695 := rfl
  have hBridge22 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0) = N3.frac (-2504564507511441953071001965135141644555187075618858734431422225638417975176364776205759659508849361737059258285030285389734504924) (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2504564507511441953071001965135141644555187075618858734431422225638417975176364776205759659508849361737059258285030285389734504924 : Int) * (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 : Int) = (-5009129015022883906142003930270283289110374151237717468862844451276835950352729552411519319017698723474118516570060570779469009848 : Int) * 1 * 17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) = N3.frac (-5009129015022883906142003930270283289110374151237717468862844451276835950352729552411519319017698723474118516570060570779469009848) (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71299188974918007633563670174797042787575521343866524794798651947327502738332269457533169238170786270631139624971924938729815639766095537177541120726877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70015177491 : Int) * (13877343208825714700918359618522393684889911613007772186100946400267534871317588264428383746929979553299362348468175435405254866481 : Int) * (71299188974918007633563670174797042787575521343866524794798651947327502738332269457533169238170786270631139624971924938729815639766095537177541120726877 : Int) = (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171 : Int) * 479740636397 * 148620282639379657273247843522927352997825604674709606502749827858517745156157096165893276675255742627052776496573395691229661750704644961841 := rfl
  have hBridge32 : ((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) = N3.frac (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171) (71299188974918007633563670174797042787575521343866524794798651947327502738332269457533169238170786270631139624971924938729815639766095537177541120726877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479740636397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70015177491 : Int) * (-70015177491 : Int) * (230151078210598561141609 : Int) = (4902125079096233055081 : Int) * 479740636397 * 479740636397 := rfl
  have hBridge37 : (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) = N3.frac (4902125079096233055081) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082F04LogY ^ 2) = (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogY) := pow_two q11EdgeS000G001082F04LogY
  have hBridge39 : (q11EdgeS000G001082F04LogY ^ 2) = N3.frac (4902125079096233055081) (230151078210598561141609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 230151078210598561141609 - (4902125079096233055081 : Int) * 1) * (230151078210598561141609 : Int) = (225248953131502328086528 : Int) * 1 * 230151078210598561141609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2)) = N3.frac (225248953131502328086528) (230151078210598561141609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (71299188974918007633563670174797042787575521343866524794798651947327502738332269457533169238170786270631139624971924938729815639766095537177541120726877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230151078210598561141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (69780545025427825470176118611894626324053399089929811486746986941067910722504486946027016764272503023803819020511020671924121904265504786504976049373184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225248953131502328086528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171 : Int) * 230151078210598561141609 * (69780545025427825470176118611894626324053399089929811486746986941067910722504486946027016764272503023803819020511020671924121904265504786504976049373184 : Int) = (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171 : Int) * 71299188974918007633563670174797042787575521343866524794798651947327502738332269457533169238170786270631139624971924938729815639766095537177541120726877 * (225248953131502328086528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))) = N3.frac (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171) (69780545025427825470176118611894626324053399089929811486746986941067910722504486946027016764272503023803819020511020671924121904265504786504976049373184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69780545025427825470176118611894626324053399089929811486746986941067910722504486946027016764272503023803819020511020671924121904265504786504976049373184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171 : Int) * (34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592 : Int) = (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171 : Int) * 1 * 69780545025427825470176118611894626324053399089929811486746986941067910722504486946027016764272503023803819020511020671924121904265504786504976049373184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2)))) = N3.frac (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171) (34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G001082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G001082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G001082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819450917813 : Int) * 274877906944 - (204862729453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G001082F04LogUp - q11EdgeS000G001082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819450917812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204862729453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (819450917812 : Int) = (1 : Int) * 1099511627776 * (204862729453 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082F04LogUp - q11EdgeS000G001082F04LogDown) / q11EdgeS000G001082F04LogDown) = N3.frac (1) (819450917812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5009129015022883906142003930270283289110374151237717468862844451276835950352729552411519319017698723474118516570060570779469009848 : Int) * 34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592 - (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171 : Int) * 17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915) * (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) = (-564150533420708354662981462565121697082455342885564875875948368254477089580311002613724188383342362688899776677907847489829631991361301680128140000918277 : Int) * 17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 * 34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) = N3.frac (-564150533420708354662981462565121697082455342885564875875948368254477089580311002613724188383342362688899776677907847489829631991361301680128140000918277) (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-564150533420708354662981462565121697082455342885564875875948368254477089580311002613724188383342362688899776677907847489829631991361301680128140000918277 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560) * (183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 : Int) = (707302140575476457624746918100356890415273486402598841139885735594362221666806006263836562687727131402264804759984999871557928458111500508100329701747561601409692222987 : Int) * 1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) + ((q11EdgeS000G001082F04LogK : Rat) * L2.lo)) = N3.frac (707302140575476457624746918100356890415273486402598841139885735594362221666806006263836562687727131402264804759984999871557928458111500508100329701747561601409692222987) (183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5009129015022883906142003930270283289110374151237717468862844451276835950352729552411519319017698723474118516570060570779469009848 : Int) * 34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592 + (971624647869455892469726929391412445005744686380041273972350845457808983900332787364011929699562144773255749485121895074825124990758721579171 : Int) * 17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915) * (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) = (-564150533313829643397341314393451734849399973934932960374143828117518496579952014384687581773301050421947940752849715046466223533130537931144680627209467 : Int) * 17038614044780545490940556542426402810574350306466453440029329757520961951309078588152841023128147014642362592145558446993522334915 * 34890272512713912735088059305947313162026699544964905743373493470533955361252243473013508382136251511901909510255510335962060952132752393252488024686592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) = N3.frac (-564150533313829643397341314393451734849399973934932960374143828117518496579952014384687581773301050421947940752849715046466223533130537931144680627209467) (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819450917812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-564150533313829643397341314393451734849399973934932960374143828117518496579952014384687581773301050421947940752849715046466223533130537931144680627209467 : Int) * 819450917812 + (1 : Int) * 1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560) * (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) = (-564150533311487874114413355277271576301247646365066102212776756282445451185092745852996930991732720654145618479410707671444176813082738636670905141134587 : Int) * 1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 * 819450917812 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) + ((q11EdgeS000G001082F04LogUp - q11EdgeS000G001082F04LogDown) / q11EdgeS000G001082F04LogDown)) = N3.frac (-564150533311487874114413355277271576301247646365066102212776756282445451185092745852996930991732720654145618479410707671444176813082738636670905141134587) (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-564150533311487874114413355277271576301247646365066102212776756282445451185092745852996930991732720654145618479410707671444176813082738636670905141134587 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560) * (183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 : Int) = (707302140585892534338316740146355054781403052222478505275498263710766760516687322411259683440140202308031159889665833956766161844786656286443980040300751669633008515573 : Int) * 1918964988199265200429843261827102223911468474973069815885542140879367544868873391015742961017493833154605023064053068477913352367301381628886841357762560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) + ((q11EdgeS000G001082F04LogUp - q11EdgeS000G001082F04LogDown) / q11EdgeS000G001082F04LogDown)) + ((q11EdgeS000G001082F04LogK : Rat) * L2.hi)) = N3.frac (707302140585892534338316740146355054781403052222478505275498263710766760516687322411259683440140202308031159889665833956766161844786656286443980040300751669633008515573) (183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249498313615 : Int) * 183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 ≤ (707302140575476457624746918100356890415273486402598841139885735594362221666806006263836562687727131402264804759984999871557928458111500508100329701747561601409692222987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20335852616196707815092685185808790445617063065886882546963357015240042156366985279321720858371359402782370384012320110111741145787854051795170764803992359604334886912 rfl
  have hInt115 : (707302140575476457624746918100356890415273486402598841139885735594362221666806006263836562687727131402264804759984999871557928458111500508100329701747561601409692222987 : Int) * 1099511627776 < ((4249498313615 : Int)+1) * 183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162670909716649476002755831452670654431193819023067071757306637804340755503399535317730182009660507925346923349971012378702932503742688477204810291196007640395665113087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) + ((q11EdgeS000G001082F04LogK : Rat) * L2.lo))) = N3.frac (4249498313615) 1099511627776 := root129_rdn_cert (4249498313615 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249498313678 : Int)-1) * 183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 < (707302140585892534338316740146355054781403052222478505275498263710766760516687322411259683440140202308031159889665833956766161844786656286443980040300751669633008515573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126514050356576856734577102511201363619363907738240515768745397548867408913311394565605214578467418428627615253734280704111733259893450110187845962538981497738675355647 rfl
  have hInt119 : (707302140585892534338316740146355054781403052222478505275498263710766760516687322411259683440140202308031159889665833956766161844786656286443980040300751669633008515573 : Int) * 1099511627776 ≤ (4249498313678 : Int) * 183006762332846183817848516638479444876810882088953954304269994819580797659766520597051902868031867328129293733983332488814673649530542528999981056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56492711976269327083271414127278081257446974350713438535524597270713388746455126031446688289564448899501678480249051784702940389637092418812135093461018502261324644352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) + ((q11EdgeS000G001082F04LogUp - q11EdgeS000G001082F04LogDown) / q11EdgeS000G001082F04LogDown)) + ((q11EdgeS000G001082F04LogK : Rat) * L2.hi))) = N3.frac (4249498313678) 1099511627776 := root129_rup_cert (4249498313678 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082F04LogPositive.lo = N3.frac (4249498313615) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G001082F04LogPositive.hi = N3.frac (2124749156839) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249498313615 : Int) * 1099511627776 = (4249498313615 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) + ((q11EdgeS000G001082F04LogK : Rat) * L2.lo))) = q11EdgeS000G001082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249498313678 : Int) * 549755813888 = (2124749156839 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082F04LogY * q11EdgeS000G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082F04LogY) * q11EdgeS000G001082F04LogP6) / ((1 : Rat) - (q11EdgeS000G001082F04LogY ^ 2))))) + ((q11EdgeS000G001082F04LogUp - q11EdgeS000G001082F04LogDown) / q11EdgeS000G001082F04LogDown)) + ((q11EdgeS000G001082F04LogK : Rat) * L2.hi))) = q11EdgeS000G001082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082F04LogValue : QI := ⟨((4249498313615 : Rat) / 1099511627776), ((2124749156839 : Rat) / 549755813888)⟩
theorem q11EdgeS000G001082F04LogValue_exact : logI q11EdgeS000G001082F04LogArgument = q11EdgeS000G001082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082F04LogArgument q11EdgeS000G001082F04LogK q11EdgeS000G001082F04LogPositive q11EdgeS000G001082F04LogValue q11EdgeS000G001082F04LogK_exact q11EdgeS000G001082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F04LogArgument = N3.frac (74528824106330754653811214813268016199503401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (74528824106330754653811214813268016199503401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74528824106330754653811214813268016199503400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F04LogPositive.lo = N3.frac (4249498313615) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082F04LogPositive.hi = N3.frac (2124749156839) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G001082F04LogValue.lo = N3.frac (4249498313615) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082F04LogValue.hi = N3.frac (2124749156839) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249498313615 : Int) * 1099511627776 = (4249498313615 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082F04LogPositive.lo = q11EdgeS000G001082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124749156839 : Int) * 549755813888 = (2124749156839 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G001082F04LogPositive.hi = q11EdgeS000G001082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082F04AtanMagnitude : Rat := ((8633007196842167306701 : Rat) / 3293266175000000000)
def q11EdgeS000G001082F04AtanReduced : Rat := ((3293266175000000000 : Rat) / 8633007196842167306701)
def q11EdgeS000G001082F04AtanRatio : Rat := ((3293266175000000000 : Rat) / 8633007196842167306701)
def q11EdgeS000G001082F04AtanDown : Rat := ((419434893 : Rat) / 1099511627776)
def q11EdgeS000G001082F04AtanUp : Rat := ((209717447 : Rat) / 549755813888)
def q11EdgeS000G001082F04AtanIndex : Nat := 0
theorem q11EdgeS000G001082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082F04AtanArgument = q11EdgeS000G001082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082F04AtanArgument = N3.frac (8633007196842167306701) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (8633007196842167306701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633007196842167306701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082F04AtanMagnitude = N3.frac (8633007196842167306701) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633007196842167306701 : Int) * 3293266175000000000 = (8633007196842167306701 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082F04AtanArgument = q11EdgeS000G001082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082F04AtanMagnitude = q11EdgeS000G001082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G001082F04AtanMagnitude = N3.frac (8633007196842167306701) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (8633007196842167306701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8629713930667167306700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (8633007196842167306701 : Int) = (3293266175000000000 : Int) * 1 * (8633007196842167306701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082F04AtanMagnitude) = N3.frac (3293266175000000000) (8633007196842167306701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082F04AtanReduced = N3.frac (3293266175000000000) (8633007196842167306701) := rfl
  have hInt14 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 8633007196842167306701 = (3293266175000000000 : Int) * 8633007196842167306701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082F04AtanMagnitude) = q11EdgeS000G001082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082F04AtanIndex_exact : atIdx q11EdgeS000G001082F04AtanReduced = q11EdgeS000G001082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G001082F04AtanReduced = N3.frac (3293266175000000000) (8633007196842167306701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8633007196842167306701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8633007196842167306700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 8633007196842167306701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8606661067442167306700 rfl
  have hBridge13 : q11EdgeS000G001082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082F04AtanIndex]
theorem q11EdgeS000G001082F04AtanRatio_exact : (q11EdgeS000G001082F04AtanReduced - (q11EdgeS000G001082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082F04AtanReduced * ((q11EdgeS000G001082F04AtanIndex : Rat) / 4)) = q11EdgeS000G001082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G001082F04AtanReduced = N3.frac (3293266175000000000) (8633007196842167306701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 8633007196842167306701) * (8633007196842167306701 : Int) = (3293266175000000000 : Int) * 8633007196842167306701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082F04AtanReduced - ((q11EdgeS000G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (8633007196842167306701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8633007196842167306701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082F04AtanReduced * ((q11EdgeS000G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082F04AtanReduced * ((q11EdgeS000G001082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (8633007196842167306701 : Int) = (3293266175000000000 : Int) * 8633007196842167306701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F04AtanReduced - ((q11EdgeS000G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F04AtanReduced * ((q11EdgeS000G001082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (8633007196842167306701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082F04AtanRatio = N3.frac (3293266175000000000) (8633007196842167306701) := rfl
  have hInt35 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8633007196842167306701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 8633007196842167306701 = (3293266175000000000 : Int) * 8633007196842167306701 := rfl
  have hBridge38 : ((q11EdgeS000G001082F04AtanReduced - ((q11EdgeS000G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F04AtanReduced * ((q11EdgeS000G001082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082F04AtanDown_exact : rdn q11EdgeS000G001082F04AtanRatio = q11EdgeS000G001082F04AtanDown := by
  have hBridge1 : q11EdgeS000G001082F04AtanRatio = N3.frac (3293266175000000000) (8633007196842167306701) := rfl
  have hInt2 : 0 < (8633007196842167306701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (419434893 : Int) * 8633007196842167306701 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2898166894625767882007 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((419434893 : Int)+1) * 8633007196842167306701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5734840302216399424693 rfl
  have hBridge5 : (rdn q11EdgeS000G001082F04AtanRatio) = N3.frac (419434893) 1099511627776 := root129_rdn_cert (419434893 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (419434893 : Int) * 1099511627776 = (419434893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082F04AtanRatio) = q11EdgeS000G001082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082F04AtanUp_exact : rup q11EdgeS000G001082F04AtanRatio = q11EdgeS000G001082F04AtanUp := by
  have hBridge1 : q11EdgeS000G001082F04AtanRatio = N3.frac (3293266175000000000) (8633007196842167306701) := rfl
  have hInt2 : 0 < (8633007196842167306701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((419434894 : Int)-1) * 8633007196842167306701 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2898166894625767882006 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (419434894 : Int) * 8633007196842167306701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5734840302216399424694 rfl
  have hBridge5 : (rup q11EdgeS000G001082F04AtanRatio) = N3.frac (419434894) 1099511627776 := root129_rup_cert (419434894 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F04AtanUp = N3.frac (209717447) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (419434894 : Int) * 549755813888 = (209717447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082F04AtanRatio) = q11EdgeS000G001082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082F04AtanH0 : Rat := ((994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G001082F04AtanH1 : Rat := ((822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G001082F04AtanH2 : Rat := ((136047209846579440742719268937548902865761482367117284535309218019593938357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G001082F04AtanH3 : Rat := ((16076516191035731406278515434396982299692983566071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G001082F04AtanH4 : Rat := ((13298182432430255728474895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G001082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F04AtanP1 : Rat := ((175925629465921449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G001082F04AtanP2 : Rat := ((30949827102980689176915638638259601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G001082F04AtanP3 : Rat := ((5444867814953313808422610927699675476312329136081849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G001082F04AtanP4 : Rat := ((957891797704398039337645162249810219063188138473431448456194268679201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G001082F04AtanP5 : Rat := ((168517717471389315508489976708559552162590841247205567395190884130462281830937646082249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G001082F04AtanP6 : Rat := ((29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G001082F04AtanH6_exact : hsum (-q11EdgeS000G001082F04AtanDown ^ 2) 6 0 = q11EdgeS000G001082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge8 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (-175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082F04AtanH5_exact : hsum (-q11EdgeS000G001082F04AtanDown ^ 2) 5 1 = q11EdgeS000G001082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge8 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (-175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-175925629465921449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH6)) = q11EdgeS000G001082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F04AtanDown ^ 2) 5 0 q11EdgeS000G001082F04AtanH6 q11EdgeS000G001082F04AtanH5 q11EdgeS000G001082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f10ce9890db02679 : q11EdgeS000G001082F04AtanH4 = N3.frac (13298182432430255728474895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanH4_exact : hsum (-q11EdgeS000G001082F04AtanDown ^ 2) 4 2 = q11EdgeS000G001082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge8 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (-175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F04AtanH4 = N3.frac (13298182432430255728474895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f10ce9890db02679
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-175925629465921449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-175925629465921449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH5) = N3.frac (-175925629465921449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-175925629465921449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298182432430255728474895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH5)) = N3.frac (13298182432430255728474895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298182432430255728474895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298182432430255728474895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH5)) = q11EdgeS000G001082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F04AtanDown ^ 2) 4 1 q11EdgeS000G001082F04AtanH5 q11EdgeS000G001082F04AtanH4 q11EdgeS000G001082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a4f853dc3301a82 : q11EdgeS000G001082F04AtanH3 = N3.frac (16076516191035731406278515434396982299692983566071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanH3_exact : hsum (-q11EdgeS000G001082F04AtanDown ^ 2) 3 3 = q11EdgeS000G001082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge8 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (-175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F04AtanH3 = N3.frac (16076516191035731406278515434396982299692983566071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a4f853dc3301a82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F04AtanH4 = N3.frac (13298182432430255728474895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f10ce9890db02679
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-175925629465921449 : Int) * (13298182432430255728474895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-259943457241994573960783161559503182058095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH4) = N3.frac (-259943457241994573960783161559503182058095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-259943457241994573960783161559503182058095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076516191035731406278515434396982299692983566071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH4)) = N3.frac (16076516191035731406278515434396982299692983566071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076516191035731406278515434396982299692983566071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076516191035731406278515434396982299692983566071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH4)) = q11EdgeS000G001082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F04AtanDown ^ 2) 3 2 q11EdgeS000G001082F04AtanH4 q11EdgeS000G001082F04AtanH3 q11EdgeS000G001082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fe06cd2b69c6ae32 : q11EdgeS000G001082F04AtanH2 = N3.frac (136047209846579440742719268937548902865761482367117284535309218019593938357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanH2_exact : hsum (-q11EdgeS000G001082F04AtanDown ^ 2) 2 4 = q11EdgeS000G001082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge8 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (-175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F04AtanH2 = N3.frac (136047209846579440742719268937548902865761482367117284535309218019593938357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe06cd2b69c6ae32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F04AtanH3 = N3.frac (16076516191035731406278515434396982299692983566071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a4f853dc3301a82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-175925629465921449 : Int) * (16076516191035731406278515434396982299692983566071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2828271230527038927723931164570590955538461075048010891895987556879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH3) = N3.frac (-2828271230527038927723931164570590955538461075048010891895987556879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2828271230527038927723931164570590955538461075048010891895987556879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047209846579440742719268937548902865761482367117284535309218019593938357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH3)) = N3.frac (136047209846579440742719268937548902865761482367117284535309218019593938357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047209846579440742719268937548902865761482367117284535309218019593938357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047209846579440742719268937548902865761482367117284535309218019593938357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH3)) = q11EdgeS000G001082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F04AtanDown ^ 2) 2 3 q11EdgeS000G001082F04AtanH3 q11EdgeS000G001082F04AtanH2 q11EdgeS000G001082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_98100f23c68e5fe8 : q11EdgeS000G001082F04AtanH1 = N3.frac (822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanH1_exact : hsum (-q11EdgeS000G001082F04AtanDown ^ 2) 1 5 = q11EdgeS000G001082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge8 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (-175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F04AtanH1 = N3.frac (822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98100f23c68e5fe8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F04AtanH2 = N3.frac (136047209846579440742719268937548902865761482367117284535309218019593938357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe06cd2b69c6ae32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-175925629465921449 : Int) * (136047209846579440742719268937548902865761482367117284535309218019593938357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-23934191029341794755256475282715850438522466680983359551521482053231760452788569703910119293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH2) = N3.frac (-23934191029341794755256475282715850438522466680983359551521482053231760452788569703910119293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-23934191029341794755256475282715850438522466680983359551521482053231760452788569703910119293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH2)) = N3.frac (822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH2)) = q11EdgeS000G001082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F04AtanDown ^ 2) 1 4 q11EdgeS000G001082F04AtanH2 q11EdgeS000G001082F04AtanH1 q11EdgeS000G001082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5ce5aaa36e35bd51 : q11EdgeS000G001082F04AtanH0 = N3.frac (994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanH0_exact : hsum (-q11EdgeS000G001082F04AtanDown ^ 2) 0 6 = q11EdgeS000G001082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge8 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (-175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F04AtanH0 = N3.frac (994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ce5aaa36e35bd51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F04AtanH1 = N3.frac (822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98100f23c68e5fe8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-175925629465921449 : Int) * (822354937026977293696699091105851715974489925539911273479532364447108434730265253393131291740223881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-48224436646959724738074178531929958586187643996914282844845105904077926565573401936559372598087096320197663739974523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH1) = N3.frac (-48224436646959724738074178531929958586187643996914282844845105904077926565573401936559372598087096320197663739974523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-48224436646959724738074178531929958586187643996914282844845105904077926565573401936559372598087096320197663739974523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH1)) = N3.frac (994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F04AtanDown ^ 2)) * q11EdgeS000G001082F04AtanH1)) = q11EdgeS000G001082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F04AtanDown ^ 2) 0 5 q11EdgeS000G001082F04AtanH1 q11EdgeS000G001082F04AtanH0 q11EdgeS000G001082F04AtanH1_exact hBridge33
theorem q11EdgeS000G001082F04AtanP0_exact : (q11EdgeS000G001082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df6b7fa5104d36e0 : q11EdgeS000G001082F04AtanP1 = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanP1_exact : (q11EdgeS000G001082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G001082F04AtanP1 = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df6b7fa5104d36e0
  have hBridge2 : q11EdgeS000G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge10 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (175925629465921449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F04AtanP0 * (q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175925629465921449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (175925629465921449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F04AtanP0 * (q11EdgeS000G001082F04AtanDown ^ 2)) = q11EdgeS000G001082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04AtanDown ^ 2) 0 q11EdgeS000G001082F04AtanP0 q11EdgeS000G001082F04AtanP1 q11EdgeS000G001082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e514d916dda6ee4c : q11EdgeS000G001082F04AtanP2 = N3.frac (30949827102980689176915638638259601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanP2_exact : (q11EdgeS000G001082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G001082F04AtanP2 = N3.frac (30949827102980689176915638638259601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e514d916dda6ee4c
  have hBridge2 : q11EdgeS000G001082F04AtanP1 = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df6b7fa5104d36e0
  have hBridge3 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge10 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175925629465921449 : Int) * (175925629465921449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30949827102980689176915638638259601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F04AtanP1 * (q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (30949827102980689176915638638259601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30949827102980689176915638638259601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30949827102980689176915638638259601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F04AtanP1 * (q11EdgeS000G001082F04AtanDown ^ 2)) = q11EdgeS000G001082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04AtanDown ^ 2) 1 q11EdgeS000G001082F04AtanP1 q11EdgeS000G001082F04AtanP2 q11EdgeS000G001082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e30226c77b474b29 : q11EdgeS000G001082F04AtanP3 = N3.frac (5444867814953313808422610927699675476312329136081849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanP3_exact : (q11EdgeS000G001082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G001082F04AtanP3 = N3.frac (5444867814953313808422610927699675476312329136081849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e30226c77b474b29
  have hBridge2 : q11EdgeS000G001082F04AtanP2 = N3.frac (30949827102980689176915638638259601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e514d916dda6ee4c
  have hBridge3 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge10 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30949827102980689176915638638259601 : Int) * (175925629465921449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5444867814953313808422610927699675476312329136081849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F04AtanP2 * (q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (5444867814953313808422610927699675476312329136081849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5444867814953313808422610927699675476312329136081849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5444867814953313808422610927699675476312329136081849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F04AtanP2 * (q11EdgeS000G001082F04AtanDown ^ 2)) = q11EdgeS000G001082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04AtanDown ^ 2) 2 q11EdgeS000G001082F04AtanP2 q11EdgeS000G001082F04AtanP3 q11EdgeS000G001082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_670244360e8cef58 : q11EdgeS000G001082F04AtanP4 = N3.frac (957891797704398039337645162249810219063188138473431448456194268679201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanP4_exact : (q11EdgeS000G001082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G001082F04AtanP4 = N3.frac (957891797704398039337645162249810219063188138473431448456194268679201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_670244360e8cef58
  have hBridge2 : q11EdgeS000G001082F04AtanP3 = N3.frac (5444867814953313808422610927699675476312329136081849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e30226c77b474b29
  have hBridge3 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge10 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5444867814953313808422610927699675476312329136081849 : Int) * (175925629465921449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (957891797704398039337645162249810219063188138473431448456194268679201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F04AtanP3 * (q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (957891797704398039337645162249810219063188138473431448456194268679201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (957891797704398039337645162249810219063188138473431448456194268679201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (957891797704398039337645162249810219063188138473431448456194268679201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F04AtanP3 * (q11EdgeS000G001082F04AtanDown ^ 2)) = q11EdgeS000G001082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04AtanDown ^ 2) 3 q11EdgeS000G001082F04AtanP3 q11EdgeS000G001082F04AtanP4 q11EdgeS000G001082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_53fb6bbcd6a671ab : q11EdgeS000G001082F04AtanP5 = N3.frac (168517717471389315508489976708559552162590841247205567395190884130462281830937646082249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanP5_exact : (q11EdgeS000G001082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G001082F04AtanP5 = N3.frac (168517717471389315508489976708559552162590841247205567395190884130462281830937646082249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53fb6bbcd6a671ab
  have hBridge2 : q11EdgeS000G001082F04AtanP4 = N3.frac (957891797704398039337645162249810219063188138473431448456194268679201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_670244360e8cef58
  have hBridge3 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge10 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (957891797704398039337645162249810219063188138473431448456194268679201 : Int) * (175925629465921449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (168517717471389315508489976708559552162590841247205567395190884130462281830937646082249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F04AtanP4 * (q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (168517717471389315508489976708559552162590841247205567395190884130462281830937646082249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168517717471389315508489976708559552162590841247205567395190884130462281830937646082249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (168517717471389315508489976708559552162590841247205567395190884130462281830937646082249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F04AtanP4 * (q11EdgeS000G001082F04AtanDown ^ 2)) = q11EdgeS000G001082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04AtanDown ^ 2) 4 q11EdgeS000G001082F04AtanP4 q11EdgeS000G001082F04AtanP5 q11EdgeS000G001082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_23741d4933c4665f : q11EdgeS000G001082F04AtanP6 = N3.frac (29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanP6_exact : (q11EdgeS000G001082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G001082F04AtanP6 = N3.frac (29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23741d4933c4665f
  have hBridge2 : q11EdgeS000G001082F04AtanP5 = N3.frac (168517717471389315508489976708559552162590841247205567395190884130462281830937646082249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53fb6bbcd6a671ab
  have hBridge3 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (419434893 : Int) * (419434893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175925629465921449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F04AtanDown ^ 2) = (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanDown) := pow_two q11EdgeS000G001082F04AtanDown
  have hBridge10 : (q11EdgeS000G001082F04AtanDown ^ 2) = N3.frac (175925629465921449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168517717471389315508489976708559552162590841247205567395190884130462281830937646082249 : Int) * (175925629465921449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F04AtanP5 * (q11EdgeS000G001082F04AtanDown ^ 2)) = N3.frac (29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F04AtanP5 * (q11EdgeS000G001082F04AtanDown ^ 2)) = q11EdgeS000G001082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F04AtanDown ^ 2) 5 q11EdgeS000G001082F04AtanP5 q11EdgeS000G001082F04AtanP6 q11EdgeS000G001082F04AtanP5_exact hBridge19
def q11EdgeS000G001082F04AtanSeries : QI := ⟨((6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Rat) / (5005 * 2 ^ 520)), ((6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G001082F04AtanShifted : QI := ⟨((6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Rat) / (5005 * 2 ^ 520)), ((6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G001082F04AtanPositive : QI := ⟨((514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G001082F04AtanValue : QI := ⟨((1726689391305 : Rat) / 1099511627776), ((1726689391307 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d4dccfb244a671b7 : q11EdgeS000G001082F04AtanSeries.lo = N3.frac (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfbddd3ba019fb67 : q11EdgeS000G001082F04AtanSeries.hi = N3.frac (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanSeries_exact : atser q11EdgeS000G001082F04AtanRatio = q11EdgeS000G001082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082F04AtanRatio q11EdgeS000G001082F04AtanDown q11EdgeS000G001082F04AtanUp q11EdgeS000G001082F04AtanH0 q11EdgeS000G001082F04AtanP6 q11EdgeS000G001082F04AtanSeries
    q11EdgeS000G001082F04AtanDown_exact q11EdgeS000G001082F04AtanUp_exact q11EdgeS000G001082F04AtanH0_exact q11EdgeS000G001082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F04AtanDown = N3.frac (419434893) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082F04AtanUp = N3.frac (209717447) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G001082F04AtanH0 = N3.frac (994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ce5aaa36e35bd51
  have hBridge7 : q11EdgeS000G001082F04AtanP6 = N3.frac (29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23741d4933c4665f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (419434893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419434893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (419434893 : Int) * (994166154839023160057804143146981039686978144051607055525521007423043430398557294359011524453480467015726401011844044975237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (416987974779127111363366954595810675654136431343624391812391962517736426963571826113841502344912463160331232325677898736875718744641 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanH0) = N3.frac (416987974779127111363366954595810675654136431343624391812391962517736426963571826113841502344912463160331232325677898736875718744641) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (419434893 : Int) * (29646585522314473941152879917482510648190421262439192284327833027352187357539068437315882150911627258801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12434812426367320489858746484831125683095109985836107534783470222749330777625351913325264237168228231751080743293 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanP6) = N3.frac (12434812426367320489858746484831125683095109985836107534783470222749330777625351913325264237168228231751080743293) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12434812426367320489858746484831125683095109985836107534783470222749330777625351913325264237168228231751080743293 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12434812426367320489858746484831125683095109985836107534783470222749330777625351913325264237168228231751080743293 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanP6) / (13 : Rat)) = N3.frac (12434812426367320489858746484831125683095109985836107534783470222749330777625351913325264237168228231751080743293) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((416987974779127111363366954595810675654136431343624391812391962517736426963571826113841502344912463160331232325677898736875718744641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12434812426367320489858746484831125683095109985836107534783470222749330777625351913325264237168228231751080743293 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanH0) - ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanP6) / (13 : Rat))) = N3.frac (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((416987974779127111363366954595810675654136431343624391812391962517736426963571826113841502344912463160331232325677898736875718744641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12434812426367320489858746484831125683095109985836107534783470222749330777625351913325264237168228231751080743293 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6553397879330907306142444005056253513474891330962907993540710857285865950080593871971697819940920547360605394278131295930048164150008624209726734283831004413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanH0) + ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanP6) / (13 : Rat))) = N3.frac (6553397879330907306142444005056253513474891330962907993540710857285865950080593871971697819940920547360605394278131295930048164150008624209726734283831004413) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((209717447 : Int) * 1099511627776 - (419434893 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G001082F04AtanUp - q11EdgeS000G001082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6553397879330907306142444005056253513474891330962907993540710857285865950080593871971697819940920547360605394278131295930048164150008624209726734283831004413 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanH0) + ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F04AtanUp - q11EdgeS000G001082F04AtanDown)) = N3.frac (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082F04AtanSeries.lo = N3.frac (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4dccfb244a671b7
  have hBridge52 : q11EdgeS000G001082F04AtanSeries.hi = N3.frac (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfbddd3ba019fb67
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanH0) - ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanP6) / (13 : Rat))) = q11EdgeS000G001082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanH0) + ((q11EdgeS000G001082F04AtanDown * q11EdgeS000G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F04AtanUp - q11EdgeS000G001082F04AtanDown)) = q11EdgeS000G001082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e7d67f13ee3ff15a : q11EdgeS000G001082F04AtanShifted.lo = N3.frac (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_726bb294b48a861d : q11EdgeS000G001082F04AtanShifted.hi = N3.frac (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanShifted_exact : atanS q11EdgeS000G001082F04AtanReduced = q11EdgeS000G001082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082F04AtanReduced q11EdgeS000G001082F04AtanRatio q11EdgeS000G001082F04AtanIndex q11EdgeS000G001082F04AtanSeries q11EdgeS000G001082F04AtanShifted
    q11EdgeS000G001082F04AtanIndex_exact q11EdgeS000G001082F04AtanRatio_exact q11EdgeS000G001082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F04AtanSeries.lo = N3.frac (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4dccfb244a671b7
  have hBridge5 : q11EdgeS000G001082F04AtanSeries.hi = N3.frac (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfbddd3ba019fb67
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082F04AtanSeries.lo) = N3.frac (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082F04AtanSeries.hi) = N3.frac (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082F04AtanShifted.lo = N3.frac (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7d67f13ee3ff15a
  have hBridge17 : q11EdgeS000G001082F04AtanShifted.hi = N3.frac (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_726bb294b48a861d
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082F04AtanSeries.lo) = q11EdgeS000G001082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082F04AtanSeries.hi) = q11EdgeS000G001082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_20f9e27738d7675f : q11EdgeS000G001082F04AtanPositive.lo = N3.frac (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79c67623957475eb : q11EdgeS000G001082F04AtanPositive.hi = N3.frac (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F04AtanPositive_exact : atanP q11EdgeS000G001082F04AtanMagnitude = q11EdgeS000G001082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082F04AtanMagnitude q11EdgeS000G001082F04AtanReduced q11EdgeS000G001082F04AtanShifted q11EdgeS000G001082F04AtanPositive
    q11EdgeS000G001082F04AtanReduced_exact q11EdgeS000G001082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F04AtanMagnitude = N3.frac (8633007196842167306701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (8633007196842167306701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8629713930667167306700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082F04AtanShifted.lo = N3.frac (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7d67f13ee3ff15a
  have hBridge24 : q11EdgeS000G001082F04AtanShifted.hi = N3.frac (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_726bb294b48a861d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (6553397894955258800473985123121147648589688691234641697578891467335946533005579424764624748643052593193382709933065086192688311741725742484564602241813335293 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F04AtanShifted.hi) = N3.frac (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (6553397879330907306142444005056253513474881756157339690703933666051072630113817888737008726138118764088533877293432524409074903696546004673988285951658668803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F04AtanShifted.lo) = N3.frac (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082F04AtanPositive.lo = N3.frac (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20f9e27738d7675f
  have hBridge46 : q11EdgeS000G001082F04AtanPositive.hi = N3.frac (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c67623957475eb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F04AtanShifted.hi) = q11EdgeS000G001082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F04AtanShifted.lo) = q11EdgeS000G001082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082F04AtanValue_exact : atanI q11EdgeS000G001082F04AtanArgument = q11EdgeS000G001082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082F04AtanArgument q11EdgeS000G001082F04AtanMagnitude q11EdgeS000G001082F04AtanPositive q11EdgeS000G001082F04AtanValue
    q11EdgeS000G001082F04AtanMagnitude_exact q11EdgeS000G001082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F04AtanArgument = N3.frac (8633007196842167306701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (8633007196842167306701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633007196842167306701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F04AtanPositive.lo = N3.frac (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20f9e27738d7675f
  have hBridge10 : q11EdgeS000G001082F04AtanPositive.hi = N3.frac (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c67623957475eb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726689391305 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53780158384564916248519836267536671808653893446314715255703936032887164753293575555359287136848153068533284941348488189915316165720375754144692040866625528901416527748661248 rfl
  have hInt13 : (514572181153969961715759891198937713188372849834852698534561119898742333585668621033635318076696996310310779042955717462894166106104034604080266669892851758923745540895562423 : Int) * 1099511627776 < ((1726689391305 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 273886241465838884939800452384906003328231975362596070171573529913535828266814347388456049104974853062270472139820274918107331214522752090493493570829912071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G001082F04AtanPositive.lo) = N3.frac (1726689391305) 1099511627776 := root129_rdn_cert (1726689391305 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726689391307 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53780160185929999583615667944876491084347501512048971025315648731979337894999289880690364066517957044406134125104341958642082967899095066731728416037462207319828135344603135 rfl
  have hInt17 : (514572181154267972572011175261141104229057089044668357764563690375166130865750178985926553525625220972734644863581329391470388211212888592231818206283854588898775153036076361 : Int) * 1099511627776 ≤ (1726689391307 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273886239664473801604704620707566184052538367296861814401961817214443655125108633063124972175305049086397622956064421149380564412344032777906457195659075392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G001082F04AtanPositive.hi) = N3.frac (1726689391307) 1099511627776 := root129_rup_cert (1726689391307 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082F04AtanValue.lo = N3.frac (1726689391305) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082F04AtanValue.hi = N3.frac (1726689391307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726689391305 : Int) * 1099511627776 = (1726689391305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082F04AtanPositive.lo) = q11EdgeS000G001082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726689391307 : Int) * 1099511627776 = (1726689391307 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082F04AtanPositive.hi) = q11EdgeS000G001082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082F04 : EV := ⟨⟨((7085246153335 : Rat) / 1099511627776), ((7085246153553 : Rat) / 1099511627776)⟩, ⟨((4249498313615 : Rat) / 2199023255552), ((2124749156839 : Rat) / 1099511627776)⟩, ⟨((1726689391305 : Rat) / 1099511627776), ((1726689391307 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082F04AtU_exact : edge q11EdgeS000G001082F04U q11EdgeS000G001082Y = q11EdgeS000G001082F04 := by
  refine q11Edge082_exact q11EdgeS000G001082F04U q11EdgeS000G001082Y q11EdgeS000G001082F04LogArgument q11EdgeS000G001082F04AtanArgument q11EdgeS000G001082F04LogValue q11EdgeS000G001082F04AtanValue q11EdgeS000G001082F04
    q11EdgeS000G001082F04LogArgument_exact q11EdgeS000G001082F04AtanArgument_exact q11EdgeS000G001082F04LogValue_exact q11EdgeS000G001082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F04U = N3.frac (8633007196842167306701) (1250001654522545245000) := rfl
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
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (8633007196842167306701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633007196842167306701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082F04LogValue.lo = N3.frac (4249498313615) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082F04LogValue.hi = N3.frac (2124749156839) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249498313615 : Int) * (2199023255552 : Int) = (4249498313615 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.lo) = N3.frac (4249498313615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124749156839 : Int) * (1099511627776 : Int) = (2124749156839 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.hi) = N3.frac (2124749156839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082F04AtanValue.lo = N3.frac (1726689391305) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082F04AtanValue.hi = N3.frac (1726689391307) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249498313615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050475058063 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050475058063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8633007196842167306701 : Int) * (2050475058063 : Int) * (2748782707773553828841117450240000 : Int) = (17701765933203239878454493303980163 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.lo) - (1 : Rat))) = N3.frac (17701765933203239878454493303980163) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1726689391305 : Int) * (4294972980896177857564246016 : Int) = (17770149272237798776171875 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082F04AtanValue.lo) = N3.frac (17770149272237798776171875) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17701765933203239878454493303980163 : Int) * 4294972980896177857564246016 + (17770149272237798776171875 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (17713138828737472069671243303980163 : Int) * 2748782707773553828841117450240000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F04AtanValue.lo)) = N3.frac (17713138828737472069671243303980163) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124749156839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025237529063 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025237529063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8633007196842167306701 : Int) * (1025237529063 : Int) * (1374391353886776914420558725120000 : Int) = (8850882966873559665927774922151163 : Int) * 1250001654522545245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.hi) - (1 : Rat))) = N3.frac (8850882966873559665927774922151163) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1726689391307 : Int) * (4294972980896177857564246016 : Int) = (17770149272258381689765625 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082F04AtanValue.hi) = N3.frac (17770149272258381689765625) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8850882966873559665927774922151163 : Int) * 4294972980896177857564246016 + (17770149272258381689765625 : Int) * 1374391353886776914420558725120000) * (1374391353886776914420558725120000 : Int) = (8856569414640682348068499922151163 : Int) * 1374391353886776914420558725120000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F04AtanValue.hi)) = N3.frac (8856569414640682348068499922151163) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7085246153335 : Int) * 2748782707773553828841117450240000 ≤ (17713138828737472069671243303980163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1070334252476011141066127193407488 rfl
  have hInt80 : (17713138828737472069671243303980163 : Int) * 1099511627776 < ((7085246153335 : Int)+1) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1678448455297542687774990256832511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F04AtanValue.lo))) = N3.frac (7085246153335) 1099511627776 := root129_rdn_cert (7085246153335 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374391353886776914420558725120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7085246153553 : Int)-1) * 1374391353886776914420558725120000 < (8856569414640682348068499922151163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1300376863171370927741630035263487 rfl
  have hInt84 : (8856569414640682348068499922151163 : Int) * 1099511627776 ≤ (7085246153553 : Int) * 1374391353886776914420558725120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74014490715405986678928689856512 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F04AtanValue.hi))) = N3.frac (7085246153553) 1099511627776 := root129_rup_cert (7085246153553 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082F04.g.lo = N3.frac (7085246153335) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7085246153335 : Int) * 1099511627776 = (7085246153335 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F04AtanValue.lo))) = q11EdgeS000G001082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082F04.g.hi = N3.frac (7085246153553) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7085246153553 : Int) * 1099511627776 = (7085246153553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F04AtanValue.hi))) = q11EdgeS000G001082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082F04.l.lo = N3.frac (4249498313615) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249498313615 : Int) * 2199023255552 = (4249498313615 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.lo) = q11EdgeS000G001082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082F04.l.hi = N3.frac (2124749156839) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124749156839 : Int) * 1099511627776 = (2124749156839 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F04LogValue.hi) = q11EdgeS000G001082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082F04.a.lo = N3.frac (1726689391305) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726689391305 : Int) * 1099511627776 = (1726689391305 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082F04AtanValue.lo = q11EdgeS000G001082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082F04.a.hi = N3.frac (1726689391307) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726689391307 : Int) * 1099511627776 = (1726689391307 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082F04AtanValue.hi = q11EdgeS000G001082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082F04_exact : edge (q11EdgeS000G001082X + frequencyEdge 4) q11EdgeS000G001082Y = q11EdgeS000G001082F04 := by
  rw [q11EdgeS000G001082F04U_exact]
  exact q11EdgeS000G001082F04AtU_exact

end Li2Lean.P0.Q11Data
end
