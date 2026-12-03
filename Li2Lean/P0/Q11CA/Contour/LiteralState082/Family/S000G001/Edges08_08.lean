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
def q11EdgeS000G001082P08U : Rat := ((1445497683337532147951 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082P08LogArgument : Rat := ((2089474398136271763846920345966415753498401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082P08AtanArgument : Rat := ((1445497683337532147951 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082P08U_exact : q11EdgeS000G001082X - pinnedEdge 8 = q11EdgeS000G001082P08U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (40 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (1445497683337532147951 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 8) = N3.frac (1445497683337532147951) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P08U = N3.frac (1445497683337532147951) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1445497683337532147951 : Int) * 1250001654522545245000 = (1445497683337532147951 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 8) = q11EdgeS000G001082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P08LogArgument_exact : q11EdgeS000G001082P08U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P08LogArgument := by
  have hBridge1 : q11EdgeS000G001082P08U = N3.frac (1445497683337532147951) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1445497683337532147951 : Int) * (1445497683337532147951 : Int) * (1562504136309100557352723993072110025000000 : Int) = (2089463552534172364716295345966415753498401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082P08U * q11EdgeS000G001082P08U) = N3.frac (2089463552534172364716295345966415753498401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08U ^ 2) = (q11EdgeS000G001082P08U * q11EdgeS000G001082P08U) := pow_two q11EdgeS000G001082P08U
  have hBridge8 : (q11EdgeS000G001082P08U ^ 2) = N3.frac (2089463552534172364716295345966415753498401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2089463552534172364716295345966415753498401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (2089474398136271763846920345966415753498401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P08U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (2089474398136271763846920345966415753498401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P08LogArgument = N3.frac (2089474398136271763846920345966415753498401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2089474398136271763846920345966415753498401 : Int) * 1562504136309100557352723993072110025000000 = (2089474398136271763846920345966415753498401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082P08U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P08AtanArgument_exact : q11EdgeS000G001082P08U / q11EdgeS000G001082Y = q11EdgeS000G001082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P08U = N3.frac (1445497683337532147951) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1445497683337532147951 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (1445497683337532147951 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P08U / q11EdgeS000G001082Y) = N3.frac (1445497683337532147951) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P08AtanArgument = N3.frac (1445497683337532147951) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1445497683337532147951 : Int) * 3293266175000000000 = (1445497683337532147951 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P08U / q11EdgeS000G001082Y) = q11EdgeS000G001082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P08LogK : Int := 1
def q11EdgeS000G001082P08LogDown : Rat := ((183791625195 : Rat) / 274877906944)
def q11EdgeS000G001082P08LogUp : Rat := ((735166500781 : Rat) / 1099511627776)
def q11EdgeS000G001082P08LogY : Rat := ((-91086281749 : Rat) / 458669532139)
theorem q11EdgeS000G001082P08LogK_exact : logRed q11EdgeS000G001082P08LogArgument = q11EdgeS000G001082P08LogK := by
  have hBridge1 : q11EdgeS000G001082P08LogArgument = N3.frac (2089474398136271763846920345966415753498401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27408913444032397163492846246415170061601 : Int) * 2089474398136271763846920345966415753498401 + (-36652845641305454899314973171136711620177 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P08LogArgument.num = (2089474398136271763846920345966415753498401 : Int) ∧ q11EdgeS000G001082P08LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (27408913444032397163492846246415170061601) (-36652845641305454899314973171136711620177) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2089474398136271763846920345966415753498401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2089474398136271763846920345966415753498401 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2089474398136271763846920345966415753498401 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2089474398136271763846920345966415753498401 : Int) * 1 * (1562504136309100557352723993072110025000000 : Int) = (2089474398136271763846920345966415753498401 : Int) * 1562504136309100557352723993072110025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P08LogArgument / pow2z (0 : Int)) = N3.frac (2089474398136271763846920345966415753498401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt41 : (4 : Int) * 1562504136309100557352723993072110025000000 < (2089474398136271763846920345966415753498401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18406649172413062129865065610807160495202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G001082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2089474398136271763846920345966415753498401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G001082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G001082P08LogDown_exact : rdn (q11EdgeS000G001082P08LogArgument / pow2z q11EdgeS000G001082P08LogK) = q11EdgeS000G001082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogArgument = N3.frac (2089474398136271763846920345966415753498401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125008272618201114705447986144220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089474398136271763846920345966415753498401 : Int) * 1 * (3125008272618201114705447986144220050000000 : Int) = (2089474398136271763846920345966415753498401 : Int) * 1562504136309100557352723993072110025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P08LogArgument / pow2z q11EdgeS000G001082P08LogK) = N3.frac (2089474398136271763846920345966415753498401) (3125008272618201114705447986144220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125008272618201114705447986144220050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735166500780 : Int) * 3125008272618201114705447986144220050000000 ≤ (2089474398136271763846920345966415753498401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1814865298934460902202682376579811123186176 rfl
  have hInt18 : (2089474398136271763846920345966415753498401 : Int) * 1099511627776 < ((735166500780 : Int)+1) * 3125008272618201114705447986144220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1310142973683740212502765609564408926813823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P08LogArgument / pow2z q11EdgeS000G001082P08LogK)) = N3.frac (735166500780) 1099511627776 := root129_rdn_cert (735166500780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P08LogDown = N3.frac (183791625195) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735166500780 : Int) * 274877906944 = (183791625195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P08LogArgument / pow2z q11EdgeS000G001082P08LogK)) = q11EdgeS000G001082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P08LogUp_exact : rup (q11EdgeS000G001082P08LogArgument / pow2z q11EdgeS000G001082P08LogK) = q11EdgeS000G001082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogArgument = N3.frac (2089474398136271763846920345966415753498401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125008272618201114705447986144220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089474398136271763846920345966415753498401 : Int) * 1 * (3125008272618201114705447986144220050000000 : Int) = (2089474398136271763846920345966415753498401 : Int) * 1562504136309100557352723993072110025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P08LogArgument / pow2z q11EdgeS000G001082P08LogK) = N3.frac (2089474398136271763846920345966415753498401) (3125008272618201114705447986144220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125008272618201114705447986144220050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735166500781 : Int)-1) * 3125008272618201114705447986144220050000000 < (2089474398136271763846920345966415753498401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1814865298934460902202682376579811123186175 rfl
  have hInt18 : (2089474398136271763846920345966415753498401 : Int) * 1099511627776 ≤ (735166500781 : Int) * 3125008272618201114705447986144220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1310142973683740212502765609564408926813824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P08LogArgument / pow2z q11EdgeS000G001082P08LogK)) = N3.frac (735166500781) 1099511627776 := root129_rup_cert (735166500781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P08LogUp = N3.frac (735166500781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735166500781 : Int) * 1099511627776 = (735166500781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P08LogArgument / pow2z q11EdgeS000G001082P08LogK)) = q11EdgeS000G001082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P08LogY_exact : logCoordinate q11EdgeS000G001082P08LogDown = q11EdgeS000G001082P08LogY := by
  have hBridge1 : q11EdgeS000G001082P08LogDown = N3.frac (183791625195) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183791625195 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91086281749 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P08LogDown - (1 : Rat)) = N3.frac (-91086281749) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183791625195 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458669532139 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P08LogDown + (1 : Rat)) = N3.frac (458669532139) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91086281749 : Int) * 274877906944 * (458669532139 : Int) = (-91086281749 : Int) * 274877906944 * (458669532139 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P08LogDown - (1 : Rat)) / (q11EdgeS000G001082P08LogDown + (1 : Rat))) = N3.frac (-91086281749) (458669532139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P08LogDown = ((q11EdgeS000G001082P08LogDown - (1 : Rat)) / (q11EdgeS000G001082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P08LogDown = N3.frac (-91086281749) (458669532139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt23 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91086281749 : Int) * 458669532139 = (-91086281749 : Int) * 458669532139 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P08LogDown = q11EdgeS000G001082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P08LogH0 : Rat := ((206734631977777332836021140910254320441450872021129409924016553028137992373169053846202614708364615488568742367118481684 : Rat) / 203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495)
def q11EdgeS000G001082P08LogH1 : Rat := ((331078857943562850529907511634225738831058455003396529497257914605679016099288154355841748273189 : Rat) / 969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095)
def q11EdgeS000G001082P08LogH2 : Rat := ((948584060904914261737288805911568951758223061081350546897407675089329824 : Rat) / 4608977130880576171624086183342465484125263038684983984348844295437474695)
def q11EdgeS000G001082P08LogH3 : Rat := ((645765186316399934343551832937138257225885843977 : Rat) / 4381620543292046342372198247112417835499814771059)
def q11EdgeS000G001082P08LogH4 : Rat := ((2388825533344424587559540 : Rat) / 20827396231548306237616779)
def q11EdgeS000G001082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P08LogP1 : Rat := ((8296710722858210499001 : Rat) / 210377739712609153915321)
def q11EdgeS000G001082P08LogP2 : Rat := ((68835408818790409782325659238039545421998001 : Rat) / 44258793366586326690628265122347654904038533041)
def q11EdgeS000G001082P08LogP3 : Rat := ((571107474459187018463106936660484022567661033276850831560634497001 : Rat) / 9311064910869850851765830673419122190152046542797947443128978374621161)
def q11EdgeS000G001082P08LogP4 : Rat := ((4738313507250008518124891036547617067967021758775627209257681642726767475981402847996001 : Rat) / 1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681)
def q11EdgeS000G001082P08LogP5 : Rat := ((39312416483865040806398323039607771680666474740638486135533800624127533043772718999431454730197372571062495001 : Rat) / 412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601)
def q11EdgeS000G001082P08LogP6 : Rat := ((326163747383150952626965447501131762226904881907979948757946546071330878450812948427435363912218780385860938144298754889564277994001 : Rat) / 86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921)
theorem q11EdgeS000G001082P08LogH6_exact : hsum (q11EdgeS000G001082P08LogY ^ 2) 6 0 = q11EdgeS000G001082P08LogH6 := by
  have hBridge1 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt2 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge6 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge8 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P08LogH5_exact : hsum (q11EdgeS000G001082P08LogY ^ 2) 5 1 = q11EdgeS000G001082P08LogH5 := by
  have hBridge1 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt2 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge6 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge8 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296710722858210499001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210377739712609153915321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH6)) = q11EdgeS000G001082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 5 0 q11EdgeS000G001082P08LogH6 q11EdgeS000G001082P08LogH5 q11EdgeS000G001082P08LogH6_exact hBridge32
theorem q11EdgeS000G001082P08LogH4_exact : hsum (q11EdgeS000G001082P08LogY ^ 2) 4 2 = q11EdgeS000G001082P08LogH4 := by
  have hBridge1 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt2 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge6 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge8 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogH4 = N3.frac (2388825533344424587559540) (20827396231548306237616779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2314155136838700693068531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296710722858210499001 : Int) * (1 : Int) * (2314155136838700693068531 : Int) = (8296710722858210499001 : Int) * 210377739712609153915321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH5) = N3.frac (8296710722858210499001) (2314155136838700693068531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2314155136838700693068531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20827396231548306237616779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2314155136838700693068531 + (8296710722858210499001 : Int) * 9) * (20827396231548306237616779 : Int) = (2388825533344424587559540 : Int) * 9 * 2314155136838700693068531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH5)) = N3.frac (2388825533344424587559540) (20827396231548306237616779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20827396231548306237616779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20827396231548306237616779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2388825533344424587559540 : Int) * 20827396231548306237616779 = (2388825533344424587559540 : Int) * 20827396231548306237616779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH5)) = q11EdgeS000G001082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 4 1 q11EdgeS000G001082P08LogH5 q11EdgeS000G001082P08LogH4 q11EdgeS000G001082P08LogH5_exact hBridge32
theorem q11EdgeS000G001082P08LogH3_exact : hsum (q11EdgeS000G001082P08LogY ^ 2) 3 3 = q11EdgeS000G001082P08LogH3 := by
  have hBridge1 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt2 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge6 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge8 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogH3 = N3.frac (645765186316399934343551832937138257225885843977) (4381620543292046342372198247112417835499814771059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P08LogH4 = N3.frac (2388825533344424587559540) (20827396231548306237616779) := rfl
  have hInt19 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20827396231548306237616779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4381620543292046342372198247112417835499814771059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296710722858210499001 : Int) * (2388825533344424587559540 : Int) * (4381620543292046342372198247112417835499814771059 : Int) = (19819394417536171147523511921078566440198019540 : Int) * 210377739712609153915321 * 20827396231548306237616779 := rfl
  have hBridge23 : ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH4) = N3.frac (19819394417536171147523511921078566440198019540) (4381620543292046342372198247112417835499814771059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4381620543292046342372198247112417835499814771059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4381620543292046342372198247112417835499814771059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4381620543292046342372198247112417835499814771059 + (19819394417536171147523511921078566440198019540 : Int) * 7) * (4381620543292046342372198247112417835499814771059 : Int) = (645765186316399934343551832937138257225885843977 : Int) * 7 * 4381620543292046342372198247112417835499814771059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH4)) = N3.frac (645765186316399934343551832937138257225885843977) (4381620543292046342372198247112417835499814771059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4381620543292046342372198247112417835499814771059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4381620543292046342372198247112417835499814771059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (645765186316399934343551832937138257225885843977 : Int) * 4381620543292046342372198247112417835499814771059 = (645765186316399934343551832937138257225885843977 : Int) * 4381620543292046342372198247112417835499814771059 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH4)) = q11EdgeS000G001082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 3 2 q11EdgeS000G001082P08LogH4 q11EdgeS000G001082P08LogH3 q11EdgeS000G001082P08LogH4_exact hBridge32
theorem q11EdgeS000G001082P08LogH2_exact : hsum (q11EdgeS000G001082P08LogY ^ 2) 2 4 = q11EdgeS000G001082P08LogH2 := by
  have hBridge1 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt2 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge6 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge8 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogH2 = N3.frac (948584060904914261737288805911568951758223061081350546897407675089329824) (4608977130880576171624086183342465484125263038684983984348844295437474695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P08LogH3 = N3.frac (645765186316399934343551832937138257225885843977) (4381620543292046342372198247112417835499814771059) := rfl
  have hInt19 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4381620543292046342372198247112417835499814771059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (921795426176115234324817236668493096825052607736996796869768859087494939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296710722858210499001 : Int) * (645765186316399934343551832937138257225885843977 : Int) * (921795426176115234324817236668493096825052607736996796869768859087494939 : Int) = (5357726945759805482494313848615170986634090668870750005527763200366977 : Int) * 210377739712609153915321 * 4381620543292046342372198247112417835499814771059 := rfl
  have hBridge23 : ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH3) = N3.frac (5357726945759805482494313848615170986634090668870750005527763200366977) (921795426176115234324817236668493096825052607736996796869768859087494939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (921795426176115234324817236668493096825052607736996796869768859087494939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4608977130880576171624086183342465484125263038684983984348844295437474695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 921795426176115234324817236668493096825052607736996796869768859087494939 + (5357726945759805482494313848615170986634090668870750005527763200366977 : Int) * 5) * (4608977130880576171624086183342465484125263038684983984348844295437474695 : Int) = (948584060904914261737288805911568951758223061081350546897407675089329824 : Int) * 5 * 921795426176115234324817236668493096825052607736996796869768859087494939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH3)) = N3.frac (948584060904914261737288805911568951758223061081350546897407675089329824) (4608977130880576171624086183342465484125263038684983984348844295437474695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4608977130880576171624086183342465484125263038684983984348844295437474695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4608977130880576171624086183342465484125263038684983984348844295437474695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (948584060904914261737288805911568951758223061081350546897407675089329824 : Int) * 4608977130880576171624086183342465484125263038684983984348844295437474695 = (948584060904914261737288805911568951758223061081350546897407675089329824 : Int) * 4608977130880576171624086183342465484125263038684983984348844295437474695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH3)) = q11EdgeS000G001082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 2 3 q11EdgeS000G001082P08LogH3 q11EdgeS000G001082P08LogH2 q11EdgeS000G001082P08LogH3_exact hBridge32
theorem q11EdgeS000G001082P08LogH1_exact : hsum (q11EdgeS000G001082P08LogY ^ 2) 1 5 = q11EdgeS000G001082P08LogH1 := by
  have hBridge1 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt2 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge6 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge8 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogH1 = N3.frac (331078857943562850529907511634225738831058455003396529497257914605679016099288154355841748273189) (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P08LogH2 = N3.frac (948584060904914261737288805911568951758223061081350546897407675089329824) (4608977130880576171624086183342465484125263038684983984348844295437474695) := rfl
  have hInt19 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4608977130880576171624086183342465484125263038684983984348844295437474695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296710722858210499001 : Int) * (948584060904914261737288805911568951758223061081350546897407675089329824 : Int) * (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 : Int) = (7870127549642187978100079827395771253184969051308545106239977647426563551766913953505711505824 : Int) * 210377739712609153915321 * 4608977130880576171624086183342465484125263038684983984348844295437474695 := rfl
  have hBridge23 : ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH2) = N3.frac (7870127549642187978100079827395771253184969051308545106239977647426563551766913953505711505824) (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 + (7870127549642187978100079827395771253184969051308545106239977647426563551766913953505711505824 : Int) * 3) * (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 : Int) = (331078857943562850529907511634225738831058455003396529497257914605679016099288154355841748273189 : Int) * 3 * 969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH2)) = N3.frac (331078857943562850529907511634225738831058455003396529497257914605679016099288154355841748273189) (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331078857943562850529907511634225738831058455003396529497257914605679016099288154355841748273189 : Int) * 969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 = (331078857943562850529907511634225738831058455003396529497257914605679016099288154355841748273189 : Int) * 969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH2)) = q11EdgeS000G001082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 1 4 q11EdgeS000G001082P08LogH2 q11EdgeS000G001082P08LogH1 q11EdgeS000G001082P08LogH2_exact hBridge32
theorem q11EdgeS000G001082P08LogH0_exact : hsum (q11EdgeS000G001082P08LogY ^ 2) 0 6 = q11EdgeS000G001082P08LogH0 := by
  have hBridge1 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt2 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge6 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge8 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P08LogH0 = N3.frac (206734631977777332836021140910254320441450872021129409924016553028137992373169053846202614708364615488568742367118481684) (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P08LogH1 = N3.frac (331078857943562850529907511634225738831058455003396529497257914605679016099288154355841748273189) (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095) := rfl
  have hInt19 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296710722858210499001 : Int) * (331078857943562850529907511634225738831058455003396529497257914605679016099288154355841748273189 : Int) * (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 : Int) = (2746865510812008124756793300093098332362001514547915111802954050438010825516311081366708035744007419937379761759584189 : Int) * 210377739712609153915321 * 969626191181761987655422295420489902733620457856263953173053810874757357642563721207008110302095 := rfl
  have hBridge23 : ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH1) = N3.frac (2746865510812008124756793300093098332362001514547915111802954050438010825516311081366708035744007419937379761759584189) (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 + (2746865510812008124756793300093098332362001514547915111802954050438010825516311081366708035744007419937379761759584189 : Int) * 1) * (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 : Int) = (206734631977777332836021140910254320441450872021129409924016553028137992373169053846202614708364615488568742367118481684 : Int) * 1 * 203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH1)) = N3.frac (206734631977777332836021140910254320441450872021129409924016553028137992373169053846202614708364615488568742367118481684) (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206734631977777332836021140910254320441450872021129409924016553028137992373169053846202614708364615488568742367118481684 : Int) * 203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 = (206734631977777332836021140910254320441450872021129409924016553028137992373169053846202614708364615488568742367118481684 : Int) * 203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P08LogY ^ 2) * q11EdgeS000G001082P08LogH1)) = q11EdgeS000G001082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 0 5 q11EdgeS000G001082P08LogH1 q11EdgeS000G001082P08LogH0 q11EdgeS000G001082P08LogH1_exact hBridge32
theorem q11EdgeS000G001082P08LogP0_exact : (q11EdgeS000G001082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P08LogP0 := by
  have hBridge1 : q11EdgeS000G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P08LogP1_exact : (q11EdgeS000G001082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P08LogP1 := by
  have hBridge1 : q11EdgeS000G001082P08LogP1 = N3.frac (8296710722858210499001) (210377739712609153915321) := rfl
  have hBridge2 : q11EdgeS000G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt4 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge8 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge10 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8296710722858210499001 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 1 * 210377739712609153915321 := rfl
  have hBridge15 : (q11EdgeS000G001082P08LogP0 * (q11EdgeS000G001082P08LogY ^ 2)) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8296710722858210499001 : Int) * 210377739712609153915321 = (8296710722858210499001 : Int) * 210377739712609153915321 := rfl
  have hBridge19 : (q11EdgeS000G001082P08LogP0 * (q11EdgeS000G001082P08LogY ^ 2)) = q11EdgeS000G001082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 0 q11EdgeS000G001082P08LogP0 q11EdgeS000G001082P08LogP1 q11EdgeS000G001082P08LogP0_exact hBridge19
theorem q11EdgeS000G001082P08LogP2_exact : (q11EdgeS000G001082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P08LogP2 := by
  have hBridge1 : q11EdgeS000G001082P08LogP2 = N3.frac (68835408818790409782325659238039545421998001) (44258793366586326690628265122347654904038533041) := rfl
  have hBridge2 : q11EdgeS000G001082P08LogP1 = N3.frac (8296710722858210499001) (210377739712609153915321) := rfl
  have hBridge3 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt4 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge8 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge10 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge9.trans hBridge8
  have hInt11 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44258793366586326690628265122347654904038533041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8296710722858210499001 : Int) * (8296710722858210499001 : Int) * (44258793366586326690628265122347654904038533041 : Int) = (68835408818790409782325659238039545421998001 : Int) * 210377739712609153915321 * 210377739712609153915321 := rfl
  have hBridge15 : (q11EdgeS000G001082P08LogP1 * (q11EdgeS000G001082P08LogY ^ 2)) = N3.frac (68835408818790409782325659238039545421998001) (44258793366586326690628265122347654904038533041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44258793366586326690628265122347654904038533041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44258793366586326690628265122347654904038533041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68835408818790409782325659238039545421998001 : Int) * 44258793366586326690628265122347654904038533041 = (68835408818790409782325659238039545421998001 : Int) * 44258793366586326690628265122347654904038533041 := rfl
  have hBridge19 : (q11EdgeS000G001082P08LogP1 * (q11EdgeS000G001082P08LogY ^ 2)) = q11EdgeS000G001082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 1 q11EdgeS000G001082P08LogP1 q11EdgeS000G001082P08LogP2 q11EdgeS000G001082P08LogP1_exact hBridge19
theorem q11EdgeS000G001082P08LogP3_exact : (q11EdgeS000G001082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P08LogP3 := by
  have hBridge1 : q11EdgeS000G001082P08LogP3 = N3.frac (571107474459187018463106936660484022567661033276850831560634497001) (9311064910869850851765830673419122190152046542797947443128978374621161) := rfl
  have hBridge2 : q11EdgeS000G001082P08LogP2 = N3.frac (68835408818790409782325659238039545421998001) (44258793366586326690628265122347654904038533041) := rfl
  have hBridge3 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt4 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge8 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge10 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge9.trans hBridge8
  have hInt11 : (44258793366586326690628265122347654904038533041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9311064910869850851765830673419122190152046542797947443128978374621161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68835408818790409782325659238039545421998001 : Int) * (8296710722858210499001 : Int) * (9311064910869850851765830673419122190152046542797947443128978374621161 : Int) = (571107474459187018463106936660484022567661033276850831560634497001 : Int) * 44258793366586326690628265122347654904038533041 * 210377739712609153915321 := rfl
  have hBridge15 : (q11EdgeS000G001082P08LogP2 * (q11EdgeS000G001082P08LogY ^ 2)) = N3.frac (571107474459187018463106936660484022567661033276850831560634497001) (9311064910869850851765830673419122190152046542797947443128978374621161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9311064910869850851765830673419122190152046542797947443128978374621161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9311064910869850851765830673419122190152046542797947443128978374621161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (571107474459187018463106936660484022567661033276850831560634497001 : Int) * 9311064910869850851765830673419122190152046542797947443128978374621161 = (571107474459187018463106936660484022567661033276850831560634497001 : Int) * 9311064910869850851765830673419122190152046542797947443128978374621161 := rfl
  have hBridge19 : (q11EdgeS000G001082P08LogP2 * (q11EdgeS000G001082P08LogY ^ 2)) = q11EdgeS000G001082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 2 q11EdgeS000G001082P08LogP2 q11EdgeS000G001082P08LogP3 q11EdgeS000G001082P08LogP2_exact hBridge19
theorem q11EdgeS000G001082P08LogP4_exact : (q11EdgeS000G001082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P08LogP4 := by
  have hBridge1 : q11EdgeS000G001082P08LogP4 = N3.frac (4738313507250008518124891036547617067967021758775627209257681642726767475981402847996001) (1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681) := rfl
  have hBridge2 : q11EdgeS000G001082P08LogP3 = N3.frac (571107474459187018463106936660484022567661033276850831560634497001) (9311064910869850851765830673419122190152046542797947443128978374621161) := rfl
  have hBridge3 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt4 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge8 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge10 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge9.trans hBridge8
  have hInt11 : (9311064910869850851765830673419122190152046542797947443128978374621161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (571107474459187018463106936660484022567661033276850831560634497001 : Int) * (8296710722858210499001 : Int) * (1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681 : Int) = (4738313507250008518124891036547617067967021758775627209257681642726767475981402847996001 : Int) * 9311064910869850851765830673419122190152046542797947443128978374621161 * 210377739712609153915321 := rfl
  have hBridge15 : (q11EdgeS000G001082P08LogP3 * (q11EdgeS000G001082P08LogY ^ 2)) = N3.frac (4738313507250008518124891036547617067967021758775627209257681642726767475981402847996001) (1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4738313507250008518124891036547617067967021758775627209257681642726767475981402847996001 : Int) * 1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681 = (4738313507250008518124891036547617067967021758775627209257681642726767475981402847996001 : Int) * 1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681 := rfl
  have hBridge19 : (q11EdgeS000G001082P08LogP3 * (q11EdgeS000G001082P08LogY ^ 2)) = q11EdgeS000G001082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 3 q11EdgeS000G001082P08LogP3 q11EdgeS000G001082P08LogP4 q11EdgeS000G001082P08LogP3_exact hBridge19
theorem q11EdgeS000G001082P08LogP5_exact : (q11EdgeS000G001082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P08LogP5 := by
  have hBridge1 : q11EdgeS000G001082P08LogP5 = N3.frac (39312416483865040806398323039607771680666474740638486135533800624127533043772718999431454730197372571062495001) (412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601) := rfl
  have hBridge2 : q11EdgeS000G001082P08LogP4 = N3.frac (4738313507250008518124891036547617067967021758775627209257681642726767475981402847996001) (1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681) := rfl
  have hBridge3 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt4 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge8 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge10 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge9.trans hBridge8
  have hInt11 : (1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4738313507250008518124891036547617067967021758775627209257681642726767475981402847996001 : Int) * (8296710722858210499001 : Int) * (412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601 : Int) = (39312416483865040806398323039607771680666474740638486135533800624127533043772718999431454730197372571062495001 : Int) * 1958840790266185833647317768526242227744687793649018087218290527019711833621340850923248707681 * 210377739712609153915321 := rfl
  have hBridge15 : (q11EdgeS000G001082P08LogP4 * (q11EdgeS000G001082P08LogY ^ 2)) = N3.frac (39312416483865040806398323039607771680666474740638486135533800624127533043772718999431454730197372571062495001) (412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39312416483865040806398323039607771680666474740638486135533800624127533043772718999431454730197372571062495001 : Int) * 412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601 = (39312416483865040806398323039607771680666474740638486135533800624127533043772718999431454730197372571062495001 : Int) * 412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601 := rfl
  have hBridge19 : (q11EdgeS000G001082P08LogP4 * (q11EdgeS000G001082P08LogY ^ 2)) = q11EdgeS000G001082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 4 q11EdgeS000G001082P08LogP4 q11EdgeS000G001082P08LogP5 q11EdgeS000G001082P08LogP4_exact hBridge19
theorem q11EdgeS000G001082P08LogP6_exact : (q11EdgeS000G001082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P08LogP6 := by
  have hBridge1 : q11EdgeS000G001082P08LogP6 = N3.frac (326163747383150952626965447501131762226904881907979948757946546071330878450812948427435363912218780385860938144298754889564277994001) (86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921) := rfl
  have hBridge2 : q11EdgeS000G001082P08LogP5 = N3.frac (39312416483865040806398323039607771680666474740638486135533800624127533043772718999431454730197372571062495001) (412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601) := rfl
  have hBridge3 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hInt4 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge8 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge10 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge9.trans hBridge8
  have hInt11 : (412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39312416483865040806398323039607771680666474740638486135533800624127533043772718999431454730197372571062495001 : Int) * (8296710722858210499001 : Int) * (86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921 : Int) = (326163747383150952626965447501131762226904881907979948757946546071330878450812948427435363912218780385860938144298754889564277994001 : Int) * 412096497913061262042958278000325701230482566679962615782249694904444407166975237908759407419435571855820934556280601 * 210377739712609153915321 := rfl
  have hBridge15 : (q11EdgeS000G001082P08LogP5 * (q11EdgeS000G001082P08LogY ^ 2)) = N3.frac (326163747383150952626965447501131762226904881907979948757946546071330878450812948427435363912218780385860938144298754889564277994001) (86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326163747383150952626965447501131762226904881907979948757946546071330878450812948427435363912218780385860938144298754889564277994001 : Int) * 86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921 = (326163747383150952626965447501131762226904881907979948757946546071330878450812948427435363912218780385860938144298754889564277994001 : Int) * 86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921 := rfl
  have hBridge19 : (q11EdgeS000G001082P08LogP5 * (q11EdgeS000G001082P08LogY ^ 2)) = q11EdgeS000G001082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08LogY ^ 2) 5 q11EdgeS000G001082P08LogP5 q11EdgeS000G001082P08LogP6 q11EdgeS000G001082P08LogP5_exact hBridge19
def q11EdgeS000G001082P08LogPositive : QI := ⟨((319543146691 : Rat) / 1099511627776), ((159771575057 : Rat) / 549755813888)⟩
theorem q11EdgeS000G001082P08LogPositive_exact : logPos q11EdgeS000G001082P08LogArgument q11EdgeS000G001082P08LogK = q11EdgeS000G001082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P08LogArgument q11EdgeS000G001082P08LogK q11EdgeS000G001082P08LogDown q11EdgeS000G001082P08LogUp q11EdgeS000G001082P08LogY q11EdgeS000G001082P08LogH0 q11EdgeS000G001082P08LogP6 q11EdgeS000G001082P08LogPositive
    q11EdgeS000G001082P08LogDown_exact q11EdgeS000G001082P08LogUp_exact q11EdgeS000G001082P08LogY_exact q11EdgeS000G001082P08LogH0_exact q11EdgeS000G001082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P08LogDown = N3.frac (183791625195) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G001082P08LogUp = N3.frac (735166500781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P08LogY = N3.frac (-91086281749) (458669532139) := rfl
  have hBridge7 : q11EdgeS000G001082P08LogH0 = N3.frac (206734631977777332836021140910254320441450872021129409924016553028137992373169053846202614708364615488568742367118481684) (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495) := rfl
  have hBridge8 : q11EdgeS000G001082P08LogP6 = N3.frac (326163747383150952626965447501131762226904881907979948757946546071330878450812948427435363912218780385860938144298754889564277994001) (86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183791625195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183791625194 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458669532139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458669532138 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91086281749 : Int) * 1 < (0 : Int) * 458669532139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91086281748 rfl
  have hBridge16 : q11EdgeS000G001082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082P08LogY) = N3.frac (91086281749) (458669532139) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91086281749) (458669532139))
  have hInt18 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91086281749 : Int) * (206734631977777332836021140910254320441450872021129409924016553028137992373169053846202614708364615488568742367118481684 : Int) * (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 : Int) = (-18830688935603651245487570857071855354974524187258334513529088430860776298153689586642963477066590833413821756005947215933919985316 : Int) * 458669532139 * 203987766466965324711264347610161222109088870506581494812213598977699981547652742764835906672620608068631362605358897495 := rfl
  have hBridge22 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0) = N3.frac (-18830688935603651245487570857071855354974524187258334513529088430860776298153689586642963477066590833413821756005947215933919985316) (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18830688935603651245487570857071855354974524187258334513529088430860776298153689586642963477066590833413821756005947215933919985316 : Int) * (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 : Int) = (-37661377871207302490975141714143710709949048374516669027058176861721552596307379173285926954133181666827643512011894431867839970632 : Int) * 1 * 93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) = N3.frac (-37661377871207302490975141714143710709949048374516669027058176861721552596307379173285926954133181666827643512011894431867839970632) (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39764781547994225982135074548793189606830547636090251933940071971036389325379997815652844423758415838926251319931396244237300591787860239486146112293019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91086281749 : Int) * (326163747383150952626965447501131762226904881907979948757946546071330878450812948427435363912218780385860938144298754889564277994001 : Int) * (39764781547994225982135074548793189606830547636090251933940071971036389325379997815652844423758415838926251319931396244237300591787860239486146112293019 : Int) = (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749 : Int) * 458669532139 * 86695929774431783586377515544866657823031685912568632511856122267760284391772763936708205498498154603029110357629662448402562547930268987921 := rfl
  have hBridge32 : ((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) = N3.frac (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749) (39764781547994225982135074548793189606830547636090251933940071971036389325379997815652844423758415838926251319931396244237300591787860239486146112293019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458669532139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91086281749 : Int) * (-91086281749 : Int) * (210377739712609153915321 : Int) = (8296710722858210499001 : Int) * 458669532139 * 458669532139 := rfl
  have hBridge37 : (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) = N3.frac (8296710722858210499001) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082P08LogY ^ 2) = (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogY) := pow_two q11EdgeS000G001082P08LogY
  have hBridge39 : (q11EdgeS000G001082P08LogY ^ 2) = N3.frac (8296710722858210499001) (210377739712609153915321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210377739712609153915321 - (8296710722858210499001 : Int) * 1) * (210377739712609153915321 : Int) = (202081028989750943416320 : Int) * 1 * 210377739712609153915321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2)) = N3.frac (202081028989750943416320) (210377739712609153915321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39764781547994225982135074548793189606830547636090251933940071971036389325379997815652844423758415838926251319931396244237300591787860239486146112293019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210377739712609153915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (38196569578837946567920506963022326879021915043713360108696126301244174975554808280460274606258252963965897539160273741860433024288942817699200216596480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (202081028989750943416320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749 : Int) * 210377739712609153915321 * (38196569578837946567920506963022326879021915043713360108696126301244174975554808280460274606258252963965897539160273741860433024288942817699200216596480 : Int) = (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749 : Int) * 39764781547994225982135074548793189606830547636090251933940071971036389325379997815652844423758415838926251319931396244237300591787860239486146112293019 * (202081028989750943416320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))) = N3.frac (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749) (38196569578837946567920506963022326879021915043713360108696126301244174975554808280460274606258252963965897539160273741860433024288942817699200216596480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38196569578837946567920506963022326879021915043713360108696126301244174975554808280460274606258252963965897539160273741860433024288942817699200216596480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749 : Int) * (19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240 : Int) = (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749 : Int) * 1 * 38196569578837946567920506963022326879021915043713360108696126301244174975554808280460274606258252963965897539160273741860433024288942817699200216596480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2)))) = N3.frac (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749) (19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G001082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G001082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G001082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735166500781 : Int) * 274877906944 - (183791625195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G001082P08LogUp - q11EdgeS000G001082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735166500780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183791625195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (735166500780 : Int) = (1 : Int) * 1099511627776 * (183791625195 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082P08LogUp - q11EdgeS000G001082P08LogDown) / q11EdgeS000G001082P08LogDown) = N3.frac (1) (735166500780) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (126048679610165223674137672977973678700772319644254088358697216794105777419330867325518906200652234781087461879228903348139428980153511298407360714768384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-37661377871207302490975141714143710709949048374516669027058176861721552596307379173285926954133181666827643512011894431867839970632 : Int) * 19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240 - (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749 : Int) * 93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805) * (126048679610165223674137672977973678700772319644254088358697216794105777419330867325518906200652234781087461879228903348139428980153511298407360714768384 : Int) = (-50737666818649067516106653462823427037949698452897624251980335433465470624438123836862203588735554049699165188124797702014833195499839300217304694395905 : Int) * 93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 * 19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) = N3.frac (-50737666818649067516106653462823427037949698452897624251980335433465470624438123836862203588735554049699165188124797702014833195499839300217304694395905) (126048679610165223674137672977973678700772319644254088358697216794105777419330867325518906200652234781087461879228903348139428980153511298407360714768384) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (126048679610165223674137672977973678700772319644254088358697216794105777419330867325518906200652234781087461879228903348139428980153511298407360714768384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-50737666818649067516106653462823427037949698452897624251980335433465470624438123836862203588735554049699165188124797702014833195499839300217304694395905 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 126048679610165223674137672977973678700772319644254088358697216794105777419330867325518906200652234781087461879228903348139428980153511298407360714768384) * (60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 : Int) = (17467794450016414410404862691082603141796364820652675331779552332589893510947719886622391959484918519075938147796995797130866441510850360356164222924375408887115984139 : Int) * 126048679610165223674137672977973678700772319644254088358697216794105777419330867325518906200652234781087461879228903348139428980153511298407360714768384 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) + ((q11EdgeS000G001082P08LogK : Rat) * L2.lo)) = N3.frac (17467794450016414410404862691082603141796364820652675331779552332589893510947719886622391959484918519075938147796995797130866441510850360356164222924375408887115984139) (60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-37661377871207302490975141714143710709949048374516669027058176861721552596307379173285926954133181666827643512011894431867839970632 : Int) * 19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240 + (29709042990451349126377526445975955690572733741693834304008901698134653445974420858558784038794706733955684347745057605900743205207335617787749 : Int) * 93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805) * (630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920 : Int) = (-253688332132448500210744224973200389755335416686687694308108613102739841045303491749999241278798023688045181499548821558900363988050144957402372697988091 : Int) * 93562973407482578484451833581503710507136255054825690145793267106035019230770816657587402614638762543888835488262025608212509091805 * 19098284789418973283960253481511163439510957521856680054348063150622087487777404140230137303129126481982948769580136870930216512144471408849600108298240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) = N3.frac (-253688332132448500210744224973200389755335416686687694308108613102739841045303491749999241278798023688045181499548821558900363988050144957402372697988091) (630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735166500780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-253688332132448500210744224973200389755335416686687694308108613102739841045303491749999241278798023688045181499548821558900363988050144957402372697988091 : Int) * 735166500780 + (1 : Int) * 630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920) * (630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920 : Int) = (-253688332131591220400820693546468712166599858314141983822612312246938643063015677410101872245378183849130070297458341957659596858736038854858575073221627 : Int) * 630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920 * 735166500780 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) + ((q11EdgeS000G001082P08LogUp - q11EdgeS000G001082P08LogDown) / q11EdgeS000G001082P08LogDown)) = N3.frac (-253688332131591220400820693546468712166599858314141983822612312246938643063015677410101872245378183849130070297458341957659596858736038854858575073221627) (630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-253688332131591220400820693546468712166599858314141983822612312246938643063015677410101872245378183849130070297458341957659596858736038854858575073221627 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920) * (60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 : Int) = (17467794637094329333151789682135159097828099508003521224761389273222711780769690621998718957756502146394639908486627042393013050641643184430780230124489235304279528181 : Int) * 630243398050826118370688364889868393503861598221270441793486083970528887096654336627594531003261173905437309396144516740697144900767556492036803573841920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) + ((q11EdgeS000G001082P08LogUp - q11EdgeS000G001082P08LogDown) / q11EdgeS000G001082P08LogDown)) + ((q11EdgeS000G001082P08LogK : Rat) * L2.hi)) = N3.frac (17467794637094329333151789682135159097828099508003521224761389273222711780769690621998718957756502146394639908486627042393013050641643184430780230124489235304279528181) (60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319543146691 : Int) * 60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 ≤ (17467794450016414410404862691082603141796364820652675331779552332589893510947719886622391959484918519075938147796995797130866441510850360356164222924375408887115984139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35392937171355789535943078751367815045054777626999623575478252858819412140627841390874356809252804364263597672134481125172054108292268904608294501578472354780087844864 rfl
  have hInt115 : (17467794450016414410404862691082603141796364820652675331779552332589893510947719886622391959484918519075938147796995797130866441510850360356164222924375408887115984139 : Int) * 1099511627776 < ((319543146691 : Int)+1) * 60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24711757009211581677081858390991765329077531163328444375102924277652230076689199684602721724230812837106384989698759073029806786937791338238843290421527645219912155135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) + ((q11EdgeS000G001082P08LogK : Rat) * L2.lo))) = N3.frac (319543146691) 1099511627776 := root129_rdn_cert (319543146691 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319543150114 : Int)-1) * 60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 < (17467794637094329333151789682135159097828099508003521224761389273222711780769690621998718957756502146394639908486627042393013050641643184430780230124489235304279528181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51472208919326483798633764378660266366385102127334925684487983231206765463574326913956467826811056499116587682159228919760913114727164840445659733997870689204574355455 rfl
  have hInt119 : (17467794637094329333151789682135159097828099508003521224761389273222711780769690621998718957756502146394639908486627042393013050641643184430780230124489235304279528181 : Int) * 1099511627776 ≤ (319543150114 : Int) * 60104694180567371213024937142359580374132308790328067950581177136471642217317041075477078533483617201369982661833240198201860895230060242847137792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8632485261240887414391172763699314007747206662993142266093193905264876753742714161520610706672560702253394979674011278440947780502895402401478058002129310795425644544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) + ((q11EdgeS000G001082P08LogUp - q11EdgeS000G001082P08LogDown) / q11EdgeS000G001082P08LogDown)) + ((q11EdgeS000G001082P08LogK : Rat) * L2.hi))) = N3.frac (319543150114) 1099511627776 := root129_rup_cert (319543150114 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082P08LogPositive.lo = N3.frac (319543146691) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G001082P08LogPositive.hi = N3.frac (159771575057) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319543146691 : Int) * 1099511627776 = (319543146691 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) + ((q11EdgeS000G001082P08LogK : Rat) * L2.lo))) = q11EdgeS000G001082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319543150114 : Int) * 549755813888 = (159771575057 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082P08LogY * q11EdgeS000G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P08LogY) * q11EdgeS000G001082P08LogP6) / ((1 : Rat) - (q11EdgeS000G001082P08LogY ^ 2))))) + ((q11EdgeS000G001082P08LogUp - q11EdgeS000G001082P08LogDown) / q11EdgeS000G001082P08LogDown)) + ((q11EdgeS000G001082P08LogK : Rat) * L2.hi))) = q11EdgeS000G001082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082P08LogValue : QI := ⟨((319543146691 : Rat) / 1099511627776), ((159771575057 : Rat) / 549755813888)⟩
theorem q11EdgeS000G001082P08LogValue_exact : logI q11EdgeS000G001082P08LogArgument = q11EdgeS000G001082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P08LogArgument q11EdgeS000G001082P08LogK q11EdgeS000G001082P08LogPositive q11EdgeS000G001082P08LogValue q11EdgeS000G001082P08LogK_exact q11EdgeS000G001082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P08LogArgument = N3.frac (2089474398136271763846920345966415753498401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (2089474398136271763846920345966415753498401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089474398136271763846920345966415753498400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P08LogPositive.lo = N3.frac (319543146691) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082P08LogPositive.hi = N3.frac (159771575057) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G001082P08LogValue.lo = N3.frac (319543146691) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082P08LogValue.hi = N3.frac (159771575057) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319543146691 : Int) * 1099511627776 = (319543146691 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082P08LogPositive.lo = q11EdgeS000G001082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159771575057 : Int) * 549755813888 = (159771575057 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G001082P08LogPositive.hi = q11EdgeS000G001082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P08AtanMagnitude : Rat := ((1445497683337532147951 : Rat) / 3293266175000000000)
def q11EdgeS000G001082P08AtanReduced : Rat := ((3293266175000000000 : Rat) / 1445497683337532147951)
def q11EdgeS000G001082P08AtanRatio : Rat := ((3293266175000000000 : Rat) / 1445497683337532147951)
def q11EdgeS000G001082P08AtanDown : Rat := ((313126103 : Rat) / 137438953472)
def q11EdgeS000G001082P08AtanUp : Rat := ((2505008825 : Rat) / 1099511627776)
def q11EdgeS000G001082P08AtanIndex : Nat := 0
theorem q11EdgeS000G001082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P08AtanArgument = q11EdgeS000G001082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P08AtanArgument = N3.frac (1445497683337532147951) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (1445497683337532147951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445497683337532147951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P08AtanMagnitude = N3.frac (1445497683337532147951) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1445497683337532147951 : Int) * 3293266175000000000 = (1445497683337532147951 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082P08AtanArgument = q11EdgeS000G001082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P08AtanMagnitude = q11EdgeS000G001082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P08AtanMagnitude = N3.frac (1445497683337532147951) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (1445497683337532147951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1442204417162532147950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (1445497683337532147951 : Int) = (3293266175000000000 : Int) * 1 * (1445497683337532147951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P08AtanMagnitude) = N3.frac (3293266175000000000) (1445497683337532147951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P08AtanReduced = N3.frac (3293266175000000000) (1445497683337532147951) := rfl
  have hInt14 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 1445497683337532147951 = (3293266175000000000 : Int) * 1445497683337532147951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P08AtanMagnitude) = q11EdgeS000G001082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P08AtanIndex_exact : atIdx q11EdgeS000G001082P08AtanReduced = q11EdgeS000G001082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P08AtanReduced = N3.frac (3293266175000000000) (1445497683337532147951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1445497683337532147951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1445497683337532147950 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 1445497683337532147951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1419151553937532147950 rfl
  have hBridge13 : q11EdgeS000G001082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P08AtanIndex]
theorem q11EdgeS000G001082P08AtanRatio_exact : (q11EdgeS000G001082P08AtanReduced - (q11EdgeS000G001082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P08AtanReduced * ((q11EdgeS000G001082P08AtanIndex : Rat) / 4)) = q11EdgeS000G001082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P08AtanReduced = N3.frac (3293266175000000000) (1445497683337532147951) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 1445497683337532147951) * (1445497683337532147951 : Int) = (3293266175000000000 : Int) * 1445497683337532147951 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P08AtanReduced - ((q11EdgeS000G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (1445497683337532147951) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1445497683337532147951 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P08AtanReduced * ((q11EdgeS000G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P08AtanReduced * ((q11EdgeS000G001082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (1445497683337532147951 : Int) = (3293266175000000000 : Int) * 1445497683337532147951 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P08AtanReduced - ((q11EdgeS000G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P08AtanReduced * ((q11EdgeS000G001082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (1445497683337532147951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P08AtanRatio = N3.frac (3293266175000000000) (1445497683337532147951) := rfl
  have hInt35 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1445497683337532147951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 1445497683337532147951 = (3293266175000000000 : Int) * 1445497683337532147951 := rfl
  have hBridge38 : ((q11EdgeS000G001082P08AtanReduced - ((q11EdgeS000G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P08AtanReduced * ((q11EdgeS000G001082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P08AtanDown_exact : rdn q11EdgeS000G001082P08AtanRatio = q11EdgeS000G001082P08AtanDown := by
  have hBridge1 : q11EdgeS000G001082P08AtanRatio = N3.frac (3293266175000000000) (1445497683337532147951) := rfl
  have hInt2 : 0 < (1445497683337532147951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2505008824 : Int) * 1445497683337532147951 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 941815475799071480376 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((2505008824 : Int)+1) * 1445497683337532147951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503682207538460667574 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P08AtanRatio) = N3.frac (2505008824) 1099511627776 := root129_rdn_cert (2505008824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2505008824 : Int) * 137438953472 = (313126103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P08AtanRatio) = q11EdgeS000G001082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P08AtanUp_exact : rup q11EdgeS000G001082P08AtanRatio = q11EdgeS000G001082P08AtanUp := by
  have hBridge1 : q11EdgeS000G001082P08AtanRatio = N3.frac (3293266175000000000) (1445497683337532147951) := rfl
  have hInt2 : 0 < (1445497683337532147951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2505008825 : Int)-1) * 1445497683337532147951 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941815475799071480375 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (2505008825 : Int) * 1445497683337532147951 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503682207538460667575 rfl
  have hBridge5 : (rup q11EdgeS000G001082P08AtanRatio) = N3.frac (2505008825) 1099511627776 := root129_rup_cert (2505008825 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P08AtanUp = N3.frac (2505008825) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2505008825 : Int) * 1099511627776 = (2505008825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P08AtanRatio) = q11EdgeS000G001082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P08AtanH0 : Rat := ((8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G001082P08AtanH1 : Rat := ((147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G001082P08AtanH2 : Rat := ((4670793442737220644141239211024956653071819755914401013069635026476597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G001082P08AtanH3 : Rat := ((35324237785416211199714278752419590436596514335 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G001082P08AtanH4 : Rat := ((207783242814656969703143 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G001082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P08AtanP1 : Rat := ((98047956379966609 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G001082P08AtanP2 : Rat := ((9613401750287834865777031954958881 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G001082P08AtanP3 : Rat := ((942574395475316284266505722831671328107602748004529 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G001082P08AtanP4 : Rat := ((92417493212437206904826717121172137568199829845399350471086400772161 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G001082P08AtanP5 : Rat := ((9061346343238903423577628280979525849846823132959597898151044144408460000328996772049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G001082P08AtanP6 : Rat := ((888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G001082P08AtanH6_exact : hsum (-q11EdgeS000G001082P08AtanDown ^ 2) 6 0 = q11EdgeS000G001082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge8 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (-98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P08AtanH5_exact : hsum (-q11EdgeS000G001082P08AtanDown ^ 2) 5 1 = q11EdgeS000G001082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge8 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (-98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-98047956379966609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH6)) = q11EdgeS000G001082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P08AtanDown ^ 2) 5 0 q11EdgeS000G001082P08AtanH6 q11EdgeS000G001082P08AtanH5 q11EdgeS000G001082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_10a41aaaf8e0e3d3 : q11EdgeS000G001082P08AtanH4 = N3.frac (207783242814656969703143) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanH4_exact : hsum (-q11EdgeS000G001082P08AtanDown ^ 2) 4 2 = q11EdgeS000G001082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge8 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (-98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P08AtanH4 = N3.frac (207783242814656969703143) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_10a41aaaf8e0e3d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-98047956379966609 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-98047956379966609 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH5) = N3.frac (-98047956379966609) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-98047956379966609 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207783242814656969703143 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH5)) = N3.frac (207783242814656969703143) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207783242814656969703143 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207783242814656969703143 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH5)) = q11EdgeS000G001082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P08AtanDown ^ 2) 4 1 q11EdgeS000G001082P08AtanH5 q11EdgeS000G001082P08AtanH4 q11EdgeS000G001082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b1f87c9d38e0c2bb : q11EdgeS000G001082P08AtanH3 = N3.frac (35324237785416211199714278752419590436596514335) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanH3_exact : hsum (-q11EdgeS000G001082P08AtanDown ^ 2) 3 3 = q11EdgeS000G001082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge8 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (-98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P08AtanH3 = N3.frac (35324237785416211199714278752419590436596514335) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b1f87c9d38e0c2bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P08AtanH4 = N3.frac (207783242814656969703143) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_10a41aaaf8e0e3d3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-98047956379966609 : Int) * (207783242814656969703143 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-20372722327979496899855922202026982352087 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH4) = N3.frac (-20372722327979496899855922202026982352087) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-20372722327979496899855922202026982352087 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324237785416211199714278752419590436596514335 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH4)) = N3.frac (35324237785416211199714278752419590436596514335) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324237785416211199714278752419590436596514335 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324237785416211199714278752419590436596514335 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH4)) = q11EdgeS000G001082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P08AtanDown ^ 2) 3 2 q11EdgeS000G001082P08AtanH4 q11EdgeS000G001082P08AtanH3 q11EdgeS000G001082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_17d6d8f657160fe5 : q11EdgeS000G001082P08AtanH2 = N3.frac (4670793442737220644141239211024956653071819755914401013069635026476597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanH2_exact : hsum (-q11EdgeS000G001082P08AtanDown ^ 2) 2 4 = q11EdgeS000G001082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge8 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (-98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P08AtanH2 = N3.frac (4670793442737220644141239211024956653071819755914401013069635026476597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_17d6d8f657160fe5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P08AtanH3 = N3.frac (35324237785416211199714278752419590436596514335) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b1f87c9d38e0c2bb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-98047956379966609 : Int) * (35324237785416211199714278752419590436596514335 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3463469325540056964230560238872227163103058150633856313089840015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH3) = N3.frac (-3463469325540056964230560238872227163103058150633856313089840015) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3463469325540056964230560238872227163103058150633856313089840015 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670793442737220644141239211024956653071819755914401013069635026476597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH3)) = N3.frac (4670793442737220644141239211024956653071819755914401013069635026476597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670793442737220644141239211024956653071819755914401013069635026476597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670793442737220644141239211024956653071819755914401013069635026476597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH3)) = q11EdgeS000G001082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P08AtanDown ^ 2) 2 3 q11EdgeS000G001082P08AtanH3 q11EdgeS000G001082P08AtanH2 q11EdgeS000G001082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c446c189211c33f : q11EdgeS000G001082P08AtanH1 = N3.frac (147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanH1_exact : hsum (-q11EdgeS000G001082P08AtanDown ^ 2) 1 5 = q11EdgeS000G001082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge8 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (-98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P08AtanH1 = N3.frac (147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1c446c189211c33f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P08AtanH2 = N3.frac (4670793442737220644141239211024956653071819755914401013069635026476597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_17d6d8f657160fe5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-98047956379966609 : Int) * (4670793442737220644141239211024956653071819755914401013069635026476597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-457961751733333075055349286187192044893281242107514716409809647214270119563669779949573 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH2) = N3.frac (-457961751733333075055349286187192044893281242107514716409809647214270119563669779949573) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-457961751733333075055349286187192044893281242107514716409809647214270119563669779949573 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH2)) = N3.frac (147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH2)) = q11EdgeS000G001082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P08AtanDown ^ 2) 1 4 q11EdgeS000G001082P08AtanH2 q11EdgeS000G001082P08AtanH1 q11EdgeS000G001082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_72a23df4f3931aad : q11EdgeS000G001082P08AtanH0 = N3.frac (8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanH0_exact : hsum (-q11EdgeS000G001082P08AtanDown ^ 2) 0 6 = q11EdgeS000G001082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge8 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (-98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P08AtanH0 = N3.frac (8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_72a23df4f3931aad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P08AtanH1 = N3.frac (147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1c446c189211c33f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-98047956379966609 : Int) * (147048076579893981019428367782765798808857981386517665578079978878122185806546304807834048507 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-14417763398263434553692381296978998624738128983812109417842536041822127741695787834342430682629301737946302763 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH1) = N3.frac (-14417763398263434553692381296978998624738128983812109417842536041822127741695787834342430682629301737946302763) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-14417763398263434553692381296978998624738128983812109417842536041822127741695787834342430682629301737946302763 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH1)) = N3.frac (8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P08AtanDown ^ 2)) * q11EdgeS000G001082P08AtanH1)) = q11EdgeS000G001082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P08AtanDown ^ 2) 0 5 q11EdgeS000G001082P08AtanH1 q11EdgeS000G001082P08AtanH0 q11EdgeS000G001082P08AtanH1_exact hBridge33
theorem q11EdgeS000G001082P08AtanP0_exact : (q11EdgeS000G001082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6f1ac1defce40cf6 : q11EdgeS000G001082P08AtanP1 = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanP1_exact : (q11EdgeS000G001082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P08AtanP1 = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6f1ac1defce40cf6
  have hBridge2 : q11EdgeS000G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge10 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (98047956379966609 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P08AtanP0 * (q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98047956379966609 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (98047956379966609 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P08AtanP0 * (q11EdgeS000G001082P08AtanDown ^ 2)) = q11EdgeS000G001082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08AtanDown ^ 2) 0 q11EdgeS000G001082P08AtanP0 q11EdgeS000G001082P08AtanP1 q11EdgeS000G001082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5d0f4005f233923d : q11EdgeS000G001082P08AtanP2 = N3.frac (9613401750287834865777031954958881) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanP2_exact : (q11EdgeS000G001082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P08AtanP2 = N3.frac (9613401750287834865777031954958881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5d0f4005f233923d
  have hBridge2 : q11EdgeS000G001082P08AtanP1 = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6f1ac1defce40cf6
  have hBridge3 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge10 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98047956379966609 : Int) * (98047956379966609 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (9613401750287834865777031954958881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P08AtanP1 * (q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (9613401750287834865777031954958881) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9613401750287834865777031954958881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (9613401750287834865777031954958881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P08AtanP1 * (q11EdgeS000G001082P08AtanDown ^ 2)) = q11EdgeS000G001082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08AtanDown ^ 2) 1 q11EdgeS000G001082P08AtanP1 q11EdgeS000G001082P08AtanP2 q11EdgeS000G001082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_64a0039c73a97523 : q11EdgeS000G001082P08AtanP3 = N3.frac (942574395475316284266505722831671328107602748004529) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanP3_exact : (q11EdgeS000G001082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P08AtanP3 = N3.frac (942574395475316284266505722831671328107602748004529) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_64a0039c73a97523
  have hBridge2 : q11EdgeS000G001082P08AtanP2 = N3.frac (9613401750287834865777031954958881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5d0f4005f233923d
  have hBridge3 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge10 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9613401750287834865777031954958881 : Int) * (98047956379966609 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (942574395475316284266505722831671328107602748004529 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P08AtanP2 * (q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (942574395475316284266505722831671328107602748004529) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (942574395475316284266505722831671328107602748004529 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (942574395475316284266505722831671328107602748004529 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P08AtanP2 * (q11EdgeS000G001082P08AtanDown ^ 2)) = q11EdgeS000G001082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08AtanDown ^ 2) 2 q11EdgeS000G001082P08AtanP2 q11EdgeS000G001082P08AtanP3 q11EdgeS000G001082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b5becc2984d0051f : q11EdgeS000G001082P08AtanP4 = N3.frac (92417493212437206904826717121172137568199829845399350471086400772161) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanP4_exact : (q11EdgeS000G001082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P08AtanP4 = N3.frac (92417493212437206904826717121172137568199829845399350471086400772161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b5becc2984d0051f
  have hBridge2 : q11EdgeS000G001082P08AtanP3 = N3.frac (942574395475316284266505722831671328107602748004529) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_64a0039c73a97523
  have hBridge3 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge10 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (942574395475316284266505722831671328107602748004529 : Int) * (98047956379966609 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (92417493212437206904826717121172137568199829845399350471086400772161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P08AtanP3 * (q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (92417493212437206904826717121172137568199829845399350471086400772161) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92417493212437206904826717121172137568199829845399350471086400772161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (92417493212437206904826717121172137568199829845399350471086400772161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P08AtanP3 * (q11EdgeS000G001082P08AtanDown ^ 2)) = q11EdgeS000G001082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08AtanDown ^ 2) 3 q11EdgeS000G001082P08AtanP3 q11EdgeS000G001082P08AtanP4 q11EdgeS000G001082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b24323f671aabfbc : q11EdgeS000G001082P08AtanP5 = N3.frac (9061346343238903423577628280979525849846823132959597898151044144408460000328996772049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanP5_exact : (q11EdgeS000G001082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P08AtanP5 = N3.frac (9061346343238903423577628280979525849846823132959597898151044144408460000328996772049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b24323f671aabfbc
  have hBridge2 : q11EdgeS000G001082P08AtanP4 = N3.frac (92417493212437206904826717121172137568199829845399350471086400772161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b5becc2984d0051f
  have hBridge3 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge10 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92417493212437206904826717121172137568199829845399350471086400772161 : Int) * (98047956379966609 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (9061346343238903423577628280979525849846823132959597898151044144408460000328996772049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P08AtanP4 * (q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (9061346343238903423577628280979525849846823132959597898151044144408460000328996772049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9061346343238903423577628280979525849846823132959597898151044144408460000328996772049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (9061346343238903423577628280979525849846823132959597898151044144408460000328996772049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P08AtanP4 * (q11EdgeS000G001082P08AtanDown ^ 2)) = q11EdgeS000G001082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08AtanDown ^ 2) 4 q11EdgeS000G001082P08AtanP4 q11EdgeS000G001082P08AtanP5 q11EdgeS000G001082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7b21f0229f3598d : q11EdgeS000G001082P08AtanP6 = N3.frac (888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanP6_exact : (q11EdgeS000G001082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P08AtanP6 = N3.frac (888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e7b21f0229f3598d
  have hBridge2 : q11EdgeS000G001082P08AtanP5 = N3.frac (9061346343238903423577628280979525849846823132959597898151044144408460000328996772049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b24323f671aabfbc
  have hBridge3 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (313126103 : Int) * (313126103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98047956379966609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P08AtanDown ^ 2) = (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanDown) := pow_two q11EdgeS000G001082P08AtanDown
  have hBridge10 : (q11EdgeS000G001082P08AtanDown ^ 2) = N3.frac (98047956379966609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9061346343238903423577628280979525849846823132959597898151044144408460000328996772049 : Int) * (98047956379966609 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P08AtanP5 * (q11EdgeS000G001082P08AtanDown ^ 2)) = N3.frac (888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P08AtanP5 * (q11EdgeS000G001082P08AtanDown ^ 2)) = q11EdgeS000G001082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P08AtanDown ^ 2) 5 q11EdgeS000G001082P08AtanP5 q11EdgeS000G001082P08AtanP6 q11EdgeS000G001082P08AtanP5_exact hBridge19
def q11EdgeS000G001082P08AtanSeries : QI := ⟨((640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Rat) / (45045 * 2 ^ 481)), ((640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G001082P08AtanShifted : QI := ⟨((640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Rat) / (45045 * 2 ^ 481)), ((640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G001082P08AtanPositive : QI := ⟨((8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G001082P08AtanValue : QI := ⟨((1724603821687 : Rat) / 1099511627776), ((1724603821689 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_db88e0bb0024ee36 : q11EdgeS000G001082P08AtanSeries.lo = N3.frac (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a856a928632e57f7 : q11EdgeS000G001082P08AtanSeries.hi = N3.frac (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanSeries_exact : atser q11EdgeS000G001082P08AtanRatio = q11EdgeS000G001082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P08AtanRatio q11EdgeS000G001082P08AtanDown q11EdgeS000G001082P08AtanUp q11EdgeS000G001082P08AtanH0 q11EdgeS000G001082P08AtanP6 q11EdgeS000G001082P08AtanSeries
    q11EdgeS000G001082P08AtanDown_exact q11EdgeS000G001082P08AtanUp_exact q11EdgeS000G001082P08AtanH0_exact q11EdgeS000G001082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P08AtanDown = N3.frac (313126103) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G001082P08AtanUp = N3.frac (2505008825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P08AtanH0 = N3.frac (8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_72a23df4f3931aad
  have hBridge7 : q11EdgeS000G001082P08AtanP6 = N3.frac (888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e7b21f0229f3598d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (313126103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313126103 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (313126103 : Int) * (8332990432731405842433785781922757088054677054605560420339363691015680952422907398972323895678218292048052458141397 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (2609276820537468757152723377430280773998188877032157336551906890067436288523513401770069986307499035772322554957386265585891 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanH0) = N3.frac (2609276820537468757152723377430280773998188877032157336551906890067436288523513401770069986307499035772322554957386265585891) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (313126103 : Int) * (888446491005657943378224871013118253612933556874345359749020604988997945500206318267150169691404511841 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (278195787452626222761018208918015380631983555061992623174343880106907284549485990134970445551258207389389685623 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanP6) = N3.frac (278195787452626222761018208918015380631983555061992623174343880106907284549485990134970445551258207389389685623) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (278195787452626222761018208918015380631983555061992623174343880106907284549485990134970445551258207389389685623 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (278195787452626222761018208918015380631983555061992623174343880106907284549485990134970445551258207389389685623 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanP6) / (13 : Rat)) = N3.frac (278195787452626222761018208918015380631983555061992623174343880106907284549485990134970445551258207389389685623) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((2609276820537468757152723377430280773998188877032157336551906890067436288523513401770069986307499035772322554957386265585891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (278195787452626222761018208918015380631983555061992623174343880106907284549485990134970445551258207389389685623 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanH0) - ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanP6) / (13 : Rat))) = N3.frac (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((2609276820537468757152723377430280773998188877032157336551906890067436288523513401770069986307499035772322554957386265585891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (278195787452626222761018208918015380631983555061992623174343880106907284549485990134970445551258207389389685623 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (640741992895410472668604344757148001139096898119496230733563303693836539428769680960234341835805380536986346076210577925776004057643622880813966767 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanH0) + ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanP6) / (13 : Rat))) = N3.frac (640741992895410472668604344757148001139096898119496230733563303693836539428769680960234341835805380536986346076210577925776004057643622880813966767) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2505008825 : Int) * 137438953472 - (313126103 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G001082P08AtanUp - q11EdgeS000G001082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((640741992895410472668604344757148001139096898119496230733563303693836539428769680960234341835805380536986346076210577925776004057643622880813966767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanH0) + ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P08AtanUp - q11EdgeS000G001082P08AtanDown)) = N3.frac (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P08AtanSeries.lo = N3.frac (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_db88e0bb0024ee36
  have hBridge52 : q11EdgeS000G001082P08AtanSeries.hi = N3.frac (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a856a928632e57f7
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanH0) - ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanP6) / (13 : Rat))) = q11EdgeS000G001082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanH0) + ((q11EdgeS000G001082P08AtanDown * q11EdgeS000G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P08AtanUp - q11EdgeS000G001082P08AtanDown)) = q11EdgeS000G001082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9d176e484d29a618 : q11EdgeS000G001082P08AtanShifted.lo = N3.frac (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30e5810d52983349 : q11EdgeS000G001082P08AtanShifted.hi = N3.frac (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanShifted_exact : atanS q11EdgeS000G001082P08AtanReduced = q11EdgeS000G001082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P08AtanReduced q11EdgeS000G001082P08AtanRatio q11EdgeS000G001082P08AtanIndex q11EdgeS000G001082P08AtanSeries q11EdgeS000G001082P08AtanShifted
    q11EdgeS000G001082P08AtanIndex_exact q11EdgeS000G001082P08AtanRatio_exact q11EdgeS000G001082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P08AtanSeries.lo = N3.frac (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_db88e0bb0024ee36
  have hBridge5 : q11EdgeS000G001082P08AtanSeries.hi = N3.frac (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a856a928632e57f7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P08AtanSeries.lo) = N3.frac (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P08AtanSeries.hi) = N3.frac (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P08AtanShifted.lo = N3.frac (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9d176e484d29a618
  have hBridge17 : q11EdgeS000G001082P08AtanShifted.hi = N3.frac (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_30e5810d52983349
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P08AtanSeries.lo) = q11EdgeS000G001082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P08AtanSeries.hi) = q11EdgeS000G001082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0a7f7ee3bf126a77 : q11EdgeS000G001082P08AtanPositive.lo = N3.frac (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63a4acfc1d287069 : q11EdgeS000G001082P08AtanPositive.hi = N3.frac (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P08AtanPositive_exact : atanP q11EdgeS000G001082P08AtanMagnitude = q11EdgeS000G001082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P08AtanMagnitude q11EdgeS000G001082P08AtanReduced q11EdgeS000G001082P08AtanShifted q11EdgeS000G001082P08AtanPositive
    q11EdgeS000G001082P08AtanReduced_exact q11EdgeS000G001082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P08AtanMagnitude = N3.frac (1445497683337532147951) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (1445497683337532147951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1442204417162532147950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P08AtanShifted.lo = N3.frac (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9d176e484d29a618
  have hBridge24 : q11EdgeS000G001082P08AtanShifted.hi = N3.frac (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_30e5810d52983349
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (640741993151195240917788816513353399000934118822306973641065194517115648976362624187328165712588785844810407097183607501981160190581639524258866607 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P08AtanShifted.hi) = N3.frac (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (640741992895410472668604344757146073242289851419772496877375501847248759782733101351355743632716239669504418138298942580588333838266414410292599377 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P08AtanShifted.lo) = N3.frac (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P08AtanPositive.lo = N3.frac (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0a7f7ee3bf126a77
  have hBridge46 : q11EdgeS000G001082P08AtanPositive.hi = N3.frac (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_63a4acfc1d287069
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P08AtanShifted.hi) = q11EdgeS000G001082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P08AtanShifted.lo) = q11EdgeS000G001082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P08AtanValue_exact : atanI q11EdgeS000G001082P08AtanArgument = q11EdgeS000G001082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P08AtanArgument q11EdgeS000G001082P08AtanMagnitude q11EdgeS000G001082P08AtanPositive q11EdgeS000G001082P08AtanValue
    q11EdgeS000G001082P08AtanMagnitude_exact q11EdgeS000G001082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P08AtanArgument = N3.frac (1445497683337532147951) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (1445497683337532147951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445497683337532147951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P08AtanPositive.lo = N3.frac (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0a7f7ee3bf126a77
  have hBridge10 : q11EdgeS000G001082P08AtanPositive.hi = N3.frac (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_63a4acfc1d287069
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724603821687 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5279520422772544593651160566007145056942694526717375448873553895609243480041395487328491260746054976096020646368555423560673633248649237500623417393967892858404864 rfl
  have hInt13 : (8413837220232370435015013958604752826156579481613522362760031555008870127948339261586666309727797916476038673909437884318041813679276721357314930615048019733325389 : Int) * 1099511627776 < ((1724603821687 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84674960260592539473536059360331453770715024382158604564660415850292880704467181979949459335083476086535662849422532384358641549688348391933382606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P08AtanPositive.lo) = N3.frac (1724603821687) 1099511627776 := root129_rdn_cert (1724603821687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724603821689 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5279520452262520580187543103882417951666725568076823251857277136666664465218654558926252305174649839248563817015203690624935827954395768369237723411404597911093247 rfl
  have hInt17 : (8413837220237249142321978377135141582458163434318197393262124788613936487355728650153622279001007220708798109049739295438081503076629947797691609232043552877631923 : Int) * 1099511627776 ≤ (1724603821689 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84674930770616552937153521485058559046683983022710801580937174792871895527208110382188414906488612933992492202774265320096446843941817523319076588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G001082P08AtanPositive.hi) = N3.frac (1724603821689) 1099511627776 := root129_rup_cert (1724603821689 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P08AtanValue.lo = N3.frac (1724603821687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P08AtanValue.hi = N3.frac (1724603821689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724603821687 : Int) * 1099511627776 = (1724603821687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P08AtanPositive.lo) = q11EdgeS000G001082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724603821689 : Int) * 1099511627776 = (1724603821689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P08AtanPositive.hi) = q11EdgeS000G001082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P08 : EV := ⟨⟨((-1082168561373 : Rat) / 1099511627776), ((-1082168559393 : Rat) / 1099511627776)⟩, ⟨((319543146691 : Rat) / 2199023255552), ((159771575057 : Rat) / 1099511627776)⟩, ⟨((1724603821687 : Rat) / 1099511627776), ((1724603821689 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P08AtU_exact : edge q11EdgeS000G001082P08U q11EdgeS000G001082Y = q11EdgeS000G001082P08 := by
  refine q11Edge082_exact q11EdgeS000G001082P08U q11EdgeS000G001082Y q11EdgeS000G001082P08LogArgument q11EdgeS000G001082P08AtanArgument q11EdgeS000G001082P08LogValue q11EdgeS000G001082P08AtanValue q11EdgeS000G001082P08
    q11EdgeS000G001082P08LogArgument_exact q11EdgeS000G001082P08AtanArgument_exact q11EdgeS000G001082P08LogValue_exact q11EdgeS000G001082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P08U = N3.frac (1445497683337532147951) (1250001654522545245000) := rfl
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
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (1445497683337532147951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445497683337532147951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P08LogValue.lo = N3.frac (319543146691) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082P08LogValue.hi = N3.frac (159771575057) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319543146691 : Int) * (2199023255552 : Int) = (319543146691 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.lo) = N3.frac (319543146691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159771575057 : Int) * (1099511627776 : Int) = (159771575057 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.hi) = N3.frac (159771575057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P08AtanValue.lo = N3.frac (1724603821687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P08AtanValue.hi = N3.frac (1724603821689) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319543146691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879480108861 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879480108861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1445497683337532147951 : Int) * (-1879480108861 : Int) * (2748782707773553828841117450240000 : Int) = (-2716784143237548227238032638093811 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2716784143237548227238032638093811) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1724603821687 : Int) * (4294972980896177857564246016 : Int) = (17748685722617276678828125 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P08AtanValue.lo) = N3.frac (17748685722617276678828125) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (161693100457267872284771614720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2716784143237548227238032638093811 : Int) * 4294972980896177857564246016 + (17748685722617276678828125 : Int) * 2748782707773553828841117450240000) * (161693100457267872284771614720000 : Int) = (-159142646139710186480210743417283 : Int) * 2748782707773553828841117450240000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P08AtanValue.lo)) = N3.frac (-159142646139710186480210743417283) (161693100457267872284771614720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159771575057 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939740052719 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.hi) - (1 : Rat)) = N3.frac (-939740052719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1445497683337532147951 : Int) * (-939740052719 : Int) * (1374391353886776914420558725120000 : Int) = (-1358392069144804828586830047828769 : Int) * 1250001654522545245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1358392069144804828586830047828769) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1724603821689 : Int) * (4294972980896177857564246016 : Int) = (17748685722637859592421875 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P08AtanValue.hi) = N3.frac (17748685722637859592421875) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1358392069144804828586830047828769 : Int) * 4294972980896177857564246016 + (17748685722637859592421875 : Int) * 1374391353886776914420558725120000) * (1374391353886776914420558725120000 : Int) = (-1352712489713560713517255047828769 : Int) * 1374391353886776914420558725120000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P08AtanValue.hi)) = N3.frac (-1352712489713560713517255047828769) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (161693100457267872284771614720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1082168561373 : Int) * 161693100457267872284771614720000 ≤ (-159142646139710186480210743417283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128831962758974371148722069307392 rfl
  have hInt80 : (-159142646139710186480210743417283 : Int) * 1099511627776 < ((-1082168561373 : Int)+1) * 161693100457267872284771614720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32861137698293501136049545412607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P08AtanValue.lo))) = N3.frac (-1082168561373) 1099511627776 := root129_rdn_cert (-1082168561373 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374391353886776914420558725120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1082168559393 : Int)-1) * 1374391353886776914420558725120000 < (-1352712489713560713517255047828769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1339819963991355918125102064992255 rfl
  have hInt84 : (-1352712489713560713517255047828769 : Int) * 1099511627776 ≤ (-1082168559393 : Int) * 1374391353886776914420558725120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34571389895420996295456660127744 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P08AtanValue.hi))) = N3.frac (-1082168559393) 1099511627776 := root129_rup_cert (-1082168559393 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P08.g.lo = N3.frac (-1082168561373) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1082168561373 : Int) * 1099511627776 = (-1082168561373 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P08AtanValue.lo))) = q11EdgeS000G001082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P08.g.hi = N3.frac (-1082168559393) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1082168559393 : Int) * 1099511627776 = (-1082168559393 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P08AtanValue.hi))) = q11EdgeS000G001082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P08.l.lo = N3.frac (319543146691) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319543146691 : Int) * 2199023255552 = (319543146691 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.lo) = q11EdgeS000G001082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P08.l.hi = N3.frac (159771575057) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159771575057 : Int) * 1099511627776 = (159771575057 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P08LogValue.hi) = q11EdgeS000G001082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P08.a.lo = N3.frac (1724603821687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724603821687 : Int) * 1099511627776 = (1724603821687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P08AtanValue.lo = q11EdgeS000G001082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P08.a.hi = N3.frac (1724603821689) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724603821689 : Int) * 1099511627776 = (1724603821689 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P08AtanValue.hi = q11EdgeS000G001082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P08_exact : edge (q11EdgeS000G001082X - pinnedEdge 8) q11EdgeS000G001082Y = q11EdgeS000G001082P08 := by
  rw [q11EdgeS000G001082P08U_exact]
  exact q11EdgeS000G001082P08AtU_exact

end Li2Lean.P0.Q11Data
end
