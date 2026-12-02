/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G034.Coordinates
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
def q11EdgeS002G034082F04U : Rat := ((2168787731639330647661 : Rat) / 314922578426440445000)
def q11EdgeS002G034082F04LogArgument : Rat := ((4707610301011178396315321221420633724770921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082F04AtanArgument : Rat := ((2168787731639330647661 : Rat) / 63008539912500000000)
theorem q11EdgeS002G034082F04U_exact : q11EdgeS002G034082X + frequencyEdge 4 = q11EdgeS002G034082F04U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 2 + (9 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (2168787731639330647661 : Int) * 314922578426440445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G034082X + frequencyEdge 4) = N3.frac (2168787731639330647661) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082F04U = N3.frac (2168787731639330647661) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2168787731639330647661 : Int) * 314922578426440445000 = (2168787731639330647661 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X + frequencyEdge 4) = q11EdgeS002G034082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082F04LogArgument_exact : q11EdgeS002G034082F04U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082F04LogArgument := by
  have hBridge1 : q11EdgeS002G034082F04U = N3.frac (2168787731639330647661) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2168787731639330647661 : Int) * (2168787731639330647661 : Int) * (99176230402757532787585873131798025000000 : Int) = (4703640224909273290807664971420633724770921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082F04U * q11EdgeS002G034082F04U) = N3.frac (4703640224909273290807664971420633724770921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04U ^ 2) = (q11EdgeS002G034082F04U * q11EdgeS002G034082F04U) := pow_two q11EdgeS002G034082F04U
  have hBridge8 : (q11EdgeS002G034082F04U ^ 2) = N3.frac (4703640224909273290807664971420633724770921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt10 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12601707982500000 : Int) * (12601707982500000 : Int) * (3967049216110301311503434925271921 : Int) = (158803044076204220306250000000000 : Int) * 62984515685288089 * 62984515685288089 := rfl
  have hBridge14 : (q11EdgeS002G034082Y * q11EdgeS002G034082Y) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G034082Y ^ 2) = (q11EdgeS002G034082Y * q11EdgeS002G034082Y) := pow_two q11EdgeS002G034082Y
  have hBridge16 : (q11EdgeS002G034082Y ^ 2) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := hBridge15.trans hBridge14
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4703640224909273290807664971420633724770921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (4707610301011178396315321221420633724770921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082F04U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (4707610301011178396315321221420633724770921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082F04LogArgument = N3.frac (4707610301011178396315321221420633724770921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4707610301011178396315321221420633724770921 : Int) * 99176230402757532787585873131798025000000 = (4707610301011178396315321221420633724770921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082F04U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082F04AtanArgument_exact : q11EdgeS002G034082F04U / q11EdgeS002G034082Y = q11EdgeS002G034082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G034082F04U = N3.frac (2168787731639330647661) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2168787731639330647661 : Int) * 62984515685288089 * (63008539912500000000 : Int) = (2168787731639330647661 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082F04U / q11EdgeS002G034082Y) = N3.frac (2168787731639330647661) (63008539912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082F04AtanArgument = N3.frac (2168787731639330647661) (63008539912500000000) := rfl
  have hInt10 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2168787731639330647661 : Int) * 63008539912500000000 = (2168787731639330647661 : Int) * 63008539912500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082F04U / q11EdgeS002G034082Y) = q11EdgeS002G034082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082F04LogK : Int := 6
def q11EdgeS002G034082F04LogDown : Rat := ((815478959143 : Rat) / 1099511627776)
def q11EdgeS002G034082F04LogUp : Rat := ((101934869893 : Rat) / 137438953472)
def q11EdgeS002G034082F04LogY : Rat := ((-284032668633 : Rat) / 1914990586919)
theorem q11EdgeS002G034082F04LogK_exact : logRed q11EdgeS002G034082F04LogArgument = q11EdgeS002G034082F04LogK := by
  have hBridge1 : q11EdgeS002G034082F04LogArgument = N3.frac (4707610301011178396315321221420633724770921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3926156928753399992748310426468386052519 : Int) * 4707610301011178396315321221420633724770921 + (186363372817525578405444261674297541326990 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082F04LogArgument.num = (4707610301011178396315321221420633724770921 : Int) ∧ q11EdgeS002G034082F04LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (-3926156928753399992748310426468386052519) (186363372817525578405444261674297541326990) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4707610301011178396315321221420633724770921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4707610301011178396315321221420633724770921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4707610301011178396315321221420633724770921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3173639372888241049202747940217536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4707610301011178396315321221420633724770921 : Int) * 1 * (3173639372888241049202747940217536800000000 : Int) = (4707610301011178396315321221420633724770921 : Int) * 99176230402757532787585873131798025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082F04LogArgument / pow2z (5 : Int)) = N3.frac (4707610301011178396315321221420633724770921) (3173639372888241049202747940217536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3173639372888241049202747940217536800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3173639372888241049202747940217536799999999 rfl
  have hInt41 : (4 : Int) * 3173639372888241049202747940217536800000000 < (4707610301011178396315321221420633724770921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1428273411480570992134971903391753974312762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G034082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G034082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4707610301011178396315321221420633724770921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G034082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G034082F04LogDown_exact : rdn (q11EdgeS002G034082F04LogArgument / pow2z q11EdgeS002G034082F04LogK) = q11EdgeS002G034082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G034082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogArgument = N3.frac (4707610301011178396315321221420633724770921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6347278745776482098405495880435073600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4707610301011178396315321221420633724770921 : Int) * 1 * (6347278745776482098405495880435073600000000 : Int) = (4707610301011178396315321221420633724770921 : Int) * 99176230402757532787585873131798025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F04LogArgument / pow2z q11EdgeS002G034082F04LogK) = N3.frac (4707610301011178396315321221420633724770921) (6347278745776482098405495880435073600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6347278745776482098405495880435073600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815478959143 : Int) * 6347278745776482098405495880435073600000000 ≤ (4707610301011178396315321221420633724770921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3573968368697796204549308597759396620701696 rfl
  have hInt18 : (4707610301011178396315321221420633724770921 : Int) * 1099511627776 < ((815478959143 : Int)+1) * 6347278745776482098405495880435073600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2773310377078685893856187282675676979298303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082F04LogArgument / pow2z q11EdgeS002G034082F04LogK)) = N3.frac (815478959143) 1099511627776 := root129_rdn_cert (815478959143 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082F04LogDown = N3.frac (815478959143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815478959143 : Int) * 1099511627776 = (815478959143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082F04LogArgument / pow2z q11EdgeS002G034082F04LogK)) = q11EdgeS002G034082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082F04LogUp_exact : rup (q11EdgeS002G034082F04LogArgument / pow2z q11EdgeS002G034082F04LogK) = q11EdgeS002G034082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G034082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogArgument = N3.frac (4707610301011178396315321221420633724770921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6347278745776482098405495880435073600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4707610301011178396315321221420633724770921 : Int) * 1 * (6347278745776482098405495880435073600000000 : Int) = (4707610301011178396315321221420633724770921 : Int) * 99176230402757532787585873131798025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F04LogArgument / pow2z q11EdgeS002G034082F04LogK) = N3.frac (4707610301011178396315321221420633724770921) (6347278745776482098405495880435073600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6347278745776482098405495880435073600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815478959144 : Int)-1) * 6347278745776482098405495880435073600000000 < (4707610301011178396315321221420633724770921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3573968368697796204549308597759396620701695 rfl
  have hInt18 : (4707610301011178396315321221420633724770921 : Int) * 1099511627776 ≤ (815478959144 : Int) * 6347278745776482098405495880435073600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2773310377078685893856187282675676979298304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082F04LogArgument / pow2z q11EdgeS002G034082F04LogK)) = N3.frac (815478959144) 1099511627776 := root129_rup_cert (815478959144 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082F04LogUp = N3.frac (101934869893) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815478959144 : Int) * 137438953472 = (101934869893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082F04LogArgument / pow2z q11EdgeS002G034082F04LogK)) = q11EdgeS002G034082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082F04LogY_exact : logCoordinate q11EdgeS002G034082F04LogDown = q11EdgeS002G034082F04LogY := by
  have hBridge1 : q11EdgeS002G034082F04LogDown = N3.frac (815478959143) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815478959143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284032668633 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082F04LogDown - (1 : Rat)) = N3.frac (-284032668633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815478959143 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914990586919 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082F04LogDown + (1 : Rat)) = N3.frac (1914990586919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284032668633 : Int) * 1099511627776 * (1914990586919 : Int) = (-284032668633 : Int) * 1099511627776 * (1914990586919 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082F04LogDown - (1 : Rat)) / (q11EdgeS002G034082F04LogDown + (1 : Rat))) = N3.frac (-284032668633) (1914990586919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082F04LogDown = ((q11EdgeS002G034082F04LogDown - (1 : Rat)) / (q11EdgeS002G034082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082F04LogDown = N3.frac (-284032668633) (1914990586919) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt23 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284032668633 : Int) * 1914990586919 = (-284032668633 : Int) * 1914990586919 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082F04LogDown = q11EdgeS002G034082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082F04LogH0 : Rat := ((36748920331118574058656437544584554701913722313547595653324317572590961970120820740730191449218519895451439050982198092655956 : Rat) / 36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055)
def q11EdgeS002G034082F04LogH1 : Rat := ((10080479928542465129441214392958972315500356133943591964546090194334901449157254593747347093858659927 : Rat) / 29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765)
def q11EdgeS002G034082F04LogH2 : Rat := ((551163971523532139675677250401974404200248115113026454873286915211318534816 : Rat) / 2712455055400013678672967849965749820673382577004297731077106768106031796455)
def q11EdgeS002G034082F04LogH3 : Rat := ((150507732486208634861956033804509918936699004918615 : Rat) / 1035517158079103128977797685616517691310965745561517)
def q11EdgeS002G034082F04LogH4 : Rat := ((41065149439529189271836372 : Rat) / 363051705850849233297343539)
def q11EdgeS002G034082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082F04LogP1 : Rat := ((80674556850783582088689 : Rat) / 3667188947988376093912561)
def q11EdgeS002G034082F04LogP2 : Rat := ((6508384123070312198021778945829014215861738721 : Rat) / 13448274780248092584127242670344385601441113578721)
def q11EdgeS002G034082F04LogP3 : Rat := ((525061004943373151191702223967149097857280155731083603591040367426769 : Rat) / 49317364643636612339508506363013633103152410490987231474129213965564214481)
def q11EdgeS002G034082F04LogP4 : Rat := ((42359063893433716715521300003689120245614866275723847128860643956518912214392431653270715841 : Rat) / 180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841)
def q11EdgeS002G034082F04LogP5 : Rat := ((3417298708216792524633645990789647654063701796813515053707378415306393070664420269752011709316933605807048979222449 : Rat) / 663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801)
def q11EdgeS002G034082F04LogP6 : Rat := ((275689058912144924712670834759810599869219607093688673421253079640506489539439138694607066853124224992602410961330954265384101950577779361 : Rat) / 2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361)
theorem q11EdgeS002G034082F04LogH6_exact : hsum (q11EdgeS002G034082F04LogY ^ 2) 6 0 = q11EdgeS002G034082F04LogH6 := by
  have hBridge1 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt2 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge6 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge8 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082F04LogH5_exact : hsum (q11EdgeS002G034082F04LogY ^ 2) 5 1 = q11EdgeS002G034082F04LogH5 := by
  have hBridge1 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt2 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge6 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge8 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80674556850783582088689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3667188947988376093912561 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH6)) = q11EdgeS002G034082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 5 0 q11EdgeS002G034082F04LogH6 q11EdgeS002G034082F04LogH5 q11EdgeS002G034082F04LogH6_exact hBridge32
theorem q11EdgeS002G034082F04LogH4_exact : hsum (q11EdgeS002G034082F04LogY ^ 2) 4 2 = q11EdgeS002G034082F04LogH4 := by
  have hBridge1 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt2 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge6 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge8 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogH4 = N3.frac (41065149439529189271836372) (363051705850849233297343539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40339078427872137033038171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80674556850783582088689 : Int) * (1 : Int) * (40339078427872137033038171 : Int) = (80674556850783582088689 : Int) * 3667188947988376093912561 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH5) = N3.frac (80674556850783582088689) (40339078427872137033038171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40339078427872137033038171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363051705850849233297343539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40339078427872137033038171 + (80674556850783582088689 : Int) * 9) * (363051705850849233297343539 : Int) = (41065149439529189271836372 : Int) * 9 * 40339078427872137033038171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH5)) = N3.frac (41065149439529189271836372) (363051705850849233297343539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363051705850849233297343539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363051705850849233297343539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41065149439529189271836372 : Int) * 363051705850849233297343539 = (41065149439529189271836372 : Int) * 363051705850849233297343539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH5)) = q11EdgeS002G034082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 4 1 q11EdgeS002G034082F04LogH5 q11EdgeS002G034082F04LogH4 q11EdgeS002G034082F04LogH5_exact hBridge32
theorem q11EdgeS002G034082F04LogH3_exact : hsum (q11EdgeS002G034082F04LogY ^ 2) 3 3 = q11EdgeS002G034082F04LogH3 := by
  have hBridge1 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt2 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge6 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge8 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogH3 = N3.frac (150507732486208634861956033804509918936699004918615) (1035517158079103128977797685616517691310965745561517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F04LogH4 = N3.frac (41065149439529189271836372) (363051705850849233297343539) := rfl
  have hInt19 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363051705850849233297343539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147931022582729018425399669373788241615852249365931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80674556850783582088689 : Int) * (41065149439529189271836372 : Int) * (147931022582729018425399669373788241615852249365931 : Int) = (368101414782802348079480632960239617263822221812 : Int) * 3667188947988376093912561 * 363051705850849233297343539 := rfl
  have hBridge23 : ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH4) = N3.frac (368101414782802348079480632960239617263822221812) (147931022582729018425399669373788241615852249365931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147931022582729018425399669373788241615852249365931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1035517158079103128977797685616517691310965745561517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147931022582729018425399669373788241615852249365931 + (368101414782802348079480632960239617263822221812 : Int) * 7) * (1035517158079103128977797685616517691310965745561517 : Int) = (150507732486208634861956033804509918936699004918615 : Int) * 7 * 147931022582729018425399669373788241615852249365931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH4)) = N3.frac (150507732486208634861956033804509918936699004918615) (1035517158079103128977797685616517691310965745561517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1035517158079103128977797685616517691310965745561517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1035517158079103128977797685616517691310965745561517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150507732486208634861956033804509918936699004918615 : Int) * 1035517158079103128977797685616517691310965745561517 = (150507732486208634861956033804509918936699004918615 : Int) * 1035517158079103128977797685616517691310965745561517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH4)) = q11EdgeS002G034082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 3 2 q11EdgeS002G034082F04LogH4 q11EdgeS002G034082F04LogH3 q11EdgeS002G034082F04LogH4_exact hBridge32
theorem q11EdgeS002G034082F04LogH2_exact : hsum (q11EdgeS002G034082F04LogY ^ 2) 2 4 = q11EdgeS002G034082F04LogH2 := by
  have hBridge1 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt2 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge6 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge8 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogH2 = N3.frac (551163971523532139675677250401974404200248115113026454873286915211318534816) (2712455055400013678672967849965749820673382577004297731077106768106031796455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F04LogH3 = N3.frac (150507732486208634861956033804509918936699004918615) (1035517158079103128977797685616517691310965745561517) := rfl
  have hInt19 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1035517158079103128977797685616517691310965745561517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (542491011080002735734593569993149964134676515400859546215421353621206359291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80674556850783582088689 : Int) * (150507732486208634861956033804509918936699004918615 : Int) * (542491011080002735734593569993149964134676515400859546215421353621206359291 : Int) = (1734592088705880788216736081764888013114319942433381731573112318022435105 : Int) * 3667188947988376093912561 * 1035517158079103128977797685616517691310965745561517 := rfl
  have hBridge23 : ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH3) = N3.frac (1734592088705880788216736081764888013114319942433381731573112318022435105) (542491011080002735734593569993149964134676515400859546215421353621206359291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542491011080002735734593569993149964134676515400859546215421353621206359291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2712455055400013678672967849965749820673382577004297731077106768106031796455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 542491011080002735734593569993149964134676515400859546215421353621206359291 + (1734592088705880788216736081764888013114319942433381731573112318022435105 : Int) * 5) * (2712455055400013678672967849965749820673382577004297731077106768106031796455 : Int) = (551163971523532139675677250401974404200248115113026454873286915211318534816 : Int) * 5 * 542491011080002735734593569993149964134676515400859546215421353621206359291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH3)) = N3.frac (551163971523532139675677250401974404200248115113026454873286915211318534816) (2712455055400013678672967849965749820673382577004297731077106768106031796455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2712455055400013678672967849965749820673382577004297731077106768106031796455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2712455055400013678672967849965749820673382577004297731077106768106031796455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (551163971523532139675677250401974404200248115113026454873286915211318534816 : Int) * 2712455055400013678672967849965749820673382577004297731077106768106031796455 = (551163971523532139675677250401974404200248115113026454873286915211318534816 : Int) * 2712455055400013678672967849965749820673382577004297731077106768106031796455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH3)) = q11EdgeS002G034082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 2 3 q11EdgeS002G034082F04LogH3 q11EdgeS002G034082F04LogH2 q11EdgeS002G034082F04LogH3_exact hBridge32
theorem q11EdgeS002G034082F04LogH1_exact : hsum (q11EdgeS002G034082F04LogY ^ 2) 1 5 = q11EdgeS002G034082F04LogH1 := by
  have hBridge1 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt2 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge6 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge8 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogH1 = N3.frac (10080479928542465129441214392958972315500356133943591964546090194334901449157254593747347093858659927) (29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F04LogH2 = N3.frac (551163971523532139675677250401974404200248115113026454873286915211318534816) (2712455055400013678672967849965749820673382577004297731077106768106031796455) := rfl
  have hInt19 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2712455055400013678672967849965749820673382577004297731077106768106031796455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9947085201078128558647962096764989341827900889197740133560446458241706338964282129008572632519771255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80674556850783582088689 : Int) * (551163971523532139675677250401974404200248115113026454873286915211318534816 : Int) * (9947085201078128558647962096764989341827900889197740133560446458241706338964282129008572632519771255 : Int) = (44464909154778856931084098731327657890818414915283943661881245364398370064324154912924820446296224 : Int) * 3667188947988376093912561 * 2712455055400013678672967849965749820673382577004297731077106768106031796455 := rfl
  have hBridge23 : ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH2) = N3.frac (44464909154778856931084098731327657890818414915283943661881245364398370064324154912924820446296224) (9947085201078128558647962096764989341827900889197740133560446458241706338964282129008572632519771255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9947085201078128558647962096764989341827900889197740133560446458241706338964282129008572632519771255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9947085201078128558647962096764989341827900889197740133560446458241706338964282129008572632519771255 + (44464909154778856931084098731327657890818414915283943661881245364398370064324154912924820446296224 : Int) * 3) * (29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765 : Int) = (10080479928542465129441214392958972315500356133943591964546090194334901449157254593747347093858659927 : Int) * 3 * 9947085201078128558647962096764989341827900889197740133560446458241706338964282129008572632519771255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH2)) = N3.frac (10080479928542465129441214392958972315500356133943591964546090194334901449157254593747347093858659927) (29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10080479928542465129441214392958972315500356133943591964546090194334901449157254593747347093858659927 : Int) * 29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765 = (10080479928542465129441214392958972315500356133943591964546090194334901449157254593747347093858659927 : Int) * 29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH2)) = q11EdgeS002G034082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 1 4 q11EdgeS002G034082F04LogH2 q11EdgeS002G034082F04LogH1 q11EdgeS002G034082F04LogH2_exact hBridge32
theorem q11EdgeS002G034082F04LogH0_exact : hsum (q11EdgeS002G034082F04LogY ^ 2) 0 6 = q11EdgeS002G034082F04LogH0 := by
  have hBridge1 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt2 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge6 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge8 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F04LogH0 = N3.frac (36748920331118574058656437544584554701913722313547595653324317572590961970120820740730191449218519895451439050982198092655956) (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F04LogH1 = N3.frac (10080479928542465129441214392958972315500356133943591964546090194334901449157254593747347093858659927) (29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765) := rfl
  have hInt19 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80674556850783582088689 : Int) * (10080479928542465129441214392958972315500356133943591964546090194334901449157254593747347093858659927 : Int) * (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 : Int) = (271079417026127308080547568523789115768628352621713740128845203556728245696489948101965207384522744180312257606716401421901 : Int) * 3667188947988376093912561 * 29841255603234385675943886290294968025483702667593220400681339374725119016892846387025717897559313765 := rfl
  have hBridge23 : ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH1) = N3.frac (271079417026127308080547568523789115768628352621713740128845203556728245696489948101965207384522744180312257606716401421901) (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 + (271079417026127308080547568523789115768628352621713740128845203556728245696489948101965207384522744180312257606716401421901 : Int) * 1) * (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 : Int) = (36748920331118574058656437544584554701913722313547595653324317572590961970120820740730191449218519895451439050982198092655956 : Int) * 1 * 36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH1)) = N3.frac (36748920331118574058656437544584554701913722313547595653324317572590961970120820740730191449218519895451439050982198092655956) (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36748920331118574058656437544584554701913722313547595653324317572590961970120820740730191449218519895451439050982198092655956 : Int) * 36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 = (36748920331118574058656437544584554701913722313547595653324317572590961970120820740730191449218519895451439050982198092655956 : Int) * 36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082F04LogY ^ 2) * q11EdgeS002G034082F04LogH1)) = q11EdgeS002G034082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 0 5 q11EdgeS002G034082F04LogH1 q11EdgeS002G034082F04LogH0 q11EdgeS002G034082F04LogH1_exact hBridge32
theorem q11EdgeS002G034082F04LogP0_exact : (q11EdgeS002G034082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082F04LogP0 := by
  have hBridge1 : q11EdgeS002G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082F04LogP1_exact : (q11EdgeS002G034082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082F04LogP1 := by
  have hBridge1 : q11EdgeS002G034082F04LogP1 = N3.frac (80674556850783582088689) (3667188947988376093912561) := rfl
  have hBridge2 : q11EdgeS002G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt4 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge8 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge10 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80674556850783582088689 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1 * 3667188947988376093912561 := rfl
  have hBridge15 : (q11EdgeS002G034082F04LogP0 * (q11EdgeS002G034082F04LogY ^ 2)) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80674556850783582088689 : Int) * 3667188947988376093912561 = (80674556850783582088689 : Int) * 3667188947988376093912561 := rfl
  have hBridge19 : (q11EdgeS002G034082F04LogP0 * (q11EdgeS002G034082F04LogY ^ 2)) = q11EdgeS002G034082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 0 q11EdgeS002G034082F04LogP0 q11EdgeS002G034082F04LogP1 q11EdgeS002G034082F04LogP0_exact hBridge19
theorem q11EdgeS002G034082F04LogP2_exact : (q11EdgeS002G034082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082F04LogP2 := by
  have hBridge1 : q11EdgeS002G034082F04LogP2 = N3.frac (6508384123070312198021778945829014215861738721) (13448274780248092584127242670344385601441113578721) := rfl
  have hBridge2 : q11EdgeS002G034082F04LogP1 = N3.frac (80674556850783582088689) (3667188947988376093912561) := rfl
  have hBridge3 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt4 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge8 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge10 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge9.trans hBridge8
  have hInt11 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13448274780248092584127242670344385601441113578721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80674556850783582088689 : Int) * (80674556850783582088689 : Int) * (13448274780248092584127242670344385601441113578721 : Int) = (6508384123070312198021778945829014215861738721 : Int) * 3667188947988376093912561 * 3667188947988376093912561 := rfl
  have hBridge15 : (q11EdgeS002G034082F04LogP1 * (q11EdgeS002G034082F04LogY ^ 2)) = N3.frac (6508384123070312198021778945829014215861738721) (13448274780248092584127242670344385601441113578721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13448274780248092584127242670344385601441113578721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13448274780248092584127242670344385601441113578721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6508384123070312198021778945829014215861738721 : Int) * 13448274780248092584127242670344385601441113578721 = (6508384123070312198021778945829014215861738721 : Int) * 13448274780248092584127242670344385601441113578721 := rfl
  have hBridge19 : (q11EdgeS002G034082F04LogP1 * (q11EdgeS002G034082F04LogY ^ 2)) = q11EdgeS002G034082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 1 q11EdgeS002G034082F04LogP1 q11EdgeS002G034082F04LogP2 q11EdgeS002G034082F04LogP1_exact hBridge19
theorem q11EdgeS002G034082F04LogP3_exact : (q11EdgeS002G034082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082F04LogP3 := by
  have hBridge1 : q11EdgeS002G034082F04LogP3 = N3.frac (525061004943373151191702223967149097857280155731083603591040367426769) (49317364643636612339508506363013633103152410490987231474129213965564214481) := rfl
  have hBridge2 : q11EdgeS002G034082F04LogP2 = N3.frac (6508384123070312198021778945829014215861738721) (13448274780248092584127242670344385601441113578721) := rfl
  have hBridge3 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt4 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge8 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge10 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge9.trans hBridge8
  have hInt11 : (13448274780248092584127242670344385601441113578721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49317364643636612339508506363013633103152410490987231474129213965564214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6508384123070312198021778945829014215861738721 : Int) * (80674556850783582088689 : Int) * (49317364643636612339508506363013633103152410490987231474129213965564214481 : Int) = (525061004943373151191702223967149097857280155731083603591040367426769 : Int) * 13448274780248092584127242670344385601441113578721 * 3667188947988376093912561 := rfl
  have hBridge15 : (q11EdgeS002G034082F04LogP2 * (q11EdgeS002G034082F04LogY ^ 2)) = N3.frac (525061004943373151191702223967149097857280155731083603591040367426769) (49317364643636612339508506363013633103152410490987231474129213965564214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49317364643636612339508506363013633103152410490987231474129213965564214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49317364643636612339508506363013633103152410490987231474129213965564214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (525061004943373151191702223967149097857280155731083603591040367426769 : Int) * 49317364643636612339508506363013633103152410490987231474129213965564214481 = (525061004943373151191702223967149097857280155731083603591040367426769 : Int) * 49317364643636612339508506363013633103152410490987231474129213965564214481 := rfl
  have hBridge19 : (q11EdgeS002G034082F04LogP2 * (q11EdgeS002G034082F04LogY ^ 2)) = q11EdgeS002G034082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 2 q11EdgeS002G034082F04LogP2 q11EdgeS002G034082F04LogP3 q11EdgeS002G034082F04LogP2_exact hBridge19
theorem q11EdgeS002G034082F04LogP4_exact : (q11EdgeS002G034082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082F04LogP4 := by
  have hBridge1 : q11EdgeS002G034082F04LogP4 = N3.frac (42359063893433716715521300003689120245614866275723847128860643956518912214392431653270715841) (180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841) := rfl
  have hBridge2 : q11EdgeS002G034082F04LogP3 = N3.frac (525061004943373151191702223967149097857280155731083603591040367426769) (49317364643636612339508506363013633103152410490987231474129213965564214481) := rfl
  have hBridge3 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt4 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge8 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge10 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge9.trans hBridge8
  have hInt11 : (49317364643636612339508506363013633103152410490987231474129213965564214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (525061004943373151191702223967149097857280155731083603591040367426769 : Int) * (80674556850783582088689 : Int) * (180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841 : Int) = (42359063893433716715521300003689120245614866275723847128860643956518912214392431653270715841 : Int) * 49317364643636612339508506363013633103152410490987231474129213965564214481 * 3667188947988376093912561 := rfl
  have hBridge15 : (q11EdgeS002G034082F04LogP3 * (q11EdgeS002G034082F04LogY ^ 2)) = N3.frac (42359063893433716715521300003689120245614866275723847128860643956518912214392431653270715841) (180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42359063893433716715521300003689120245614866275723847128860643956518912214392431653270715841 : Int) * 180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841 = (42359063893433716715521300003689120245614866275723847128860643956518912214392431653270715841 : Int) * 180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841 := rfl
  have hBridge19 : (q11EdgeS002G034082F04LogP3 * (q11EdgeS002G034082F04LogY ^ 2)) = q11EdgeS002G034082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 3 q11EdgeS002G034082F04LogP3 q11EdgeS002G034082F04LogP4 q11EdgeS002G034082F04LogP3_exact hBridge19
theorem q11EdgeS002G034082F04LogP5_exact : (q11EdgeS002G034082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082F04LogP5 := by
  have hBridge1 : q11EdgeS002G034082F04LogP5 = N3.frac (3417298708216792524633645990789647654063701796813515053707378415306393070664420269752011709316933605807048979222449) (663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801) := rfl
  have hBridge2 : q11EdgeS002G034082F04LogP4 = N3.frac (42359063893433716715521300003689120245614866275723847128860643956518912214392431653270715841) (180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841) := rfl
  have hBridge3 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt4 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge8 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge10 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge9.trans hBridge8
  have hInt11 : (180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42359063893433716715521300003689120245614866275723847128860643956518912214392431653270715841 : Int) * (80674556850783582088689 : Int) * (663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801 : Int) = (3417298708216792524633645990789647654063701796813515053707378415306393070664420269752011709316933605807048979222449 : Int) * 180856094565056882884508401759363442578689107076322547882917208331667387981168765981974047863995841 * 3667188947988376093912561 := rfl
  have hBridge15 : (q11EdgeS002G034082F04LogP4 * (q11EdgeS002G034082F04LogY ^ 2)) = N3.frac (3417298708216792524633645990789647654063701796813515053707378415306393070664420269752011709316933605807048979222449) (663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3417298708216792524633645990789647654063701796813515053707378415306393070664420269752011709316933605807048979222449 : Int) * 663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801 = (3417298708216792524633645990789647654063701796813515053707378415306393070664420269752011709316933605807048979222449 : Int) * 663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801 := rfl
  have hBridge19 : (q11EdgeS002G034082F04LogP4 * (q11EdgeS002G034082F04LogY ^ 2)) = q11EdgeS002G034082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 4 q11EdgeS002G034082F04LogP4 q11EdgeS002G034082F04LogP5 q11EdgeS002G034082F04LogP4_exact hBridge19
theorem q11EdgeS002G034082F04LogP6_exact : (q11EdgeS002G034082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082F04LogP6 := by
  have hBridge1 : q11EdgeS002G034082F04LogP6 = N3.frac (275689058912144924712670834759810599869219607093688673421253079640506489539439138694607066853124224992602410961330954265384101950577779361) (2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361) := rfl
  have hBridge2 : q11EdgeS002G034082F04LogP5 = N3.frac (3417298708216792524633645990789647654063701796813515053707378415306393070664420269752011709316933605807048979222449) (663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801) := rfl
  have hBridge3 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hInt4 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge8 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge10 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge9.trans hBridge8
  have hInt11 : (663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3417298708216792524633645990789647654063701796813515053707378415306393070664420269752011709316933605807048979222449 : Int) * (80674556850783582088689 : Int) * (2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361 : Int) = (275689058912144924712670834759810599869219607093688673421253079640506489539439138694607066853124224992602410961330954265384101950577779361 : Int) * 663233471165317213646834363201104828839001708380470580239917679436986067716806014411422295306072675477656850788645121658801 * 3667188947988376093912561 := rfl
  have hBridge15 : (q11EdgeS002G034082F04LogP5 * (q11EdgeS002G034082F04LogY ^ 2)) = N3.frac (275689058912144924712670834759810599869219607093688673421253079640506489539439138694607066853124224992602410961330954265384101950577779361) (2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275689058912144924712670834759810599869219607093688673421253079640506489539439138694607066853124224992602410961330954265384101950577779361 : Int) * 2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361 = (275689058912144924712670834759810599869219607093688673421253079640506489539439138694607066853124224992602410961330954265384101950577779361 : Int) * 2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361 := rfl
  have hBridge19 : (q11EdgeS002G034082F04LogP5 * (q11EdgeS002G034082F04LogY ^ 2)) = q11EdgeS002G034082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04LogY ^ 2) 5 q11EdgeS002G034082F04LogP5 q11EdgeS002G034082F04LogP6 q11EdgeS002G034082F04LogP5_exact hBridge19
def q11EdgeS002G034082F04LogPositive : QI := ⟨((4144683511 : Rat) / 1073741824), ((2122077957671 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082F04LogPositive_exact : logPos q11EdgeS002G034082F04LogArgument q11EdgeS002G034082F04LogK = q11EdgeS002G034082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082F04LogArgument q11EdgeS002G034082F04LogK q11EdgeS002G034082F04LogDown q11EdgeS002G034082F04LogUp q11EdgeS002G034082F04LogY q11EdgeS002G034082F04LogH0 q11EdgeS002G034082F04LogP6 q11EdgeS002G034082F04LogPositive
    q11EdgeS002G034082F04LogDown_exact q11EdgeS002G034082F04LogUp_exact q11EdgeS002G034082F04LogY_exact q11EdgeS002G034082F04LogH0_exact q11EdgeS002G034082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F04LogDown = N3.frac (815478959143) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082F04LogUp = N3.frac (101934869893) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G034082F04LogY = N3.frac (-284032668633) (1914990586919) := rfl
  have hBridge7 : q11EdgeS002G034082F04LogH0 = N3.frac (36748920331118574058656437544584554701913722313547595653324317572590961970120820740730191449218519895451439050982198092655956) (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055) := rfl
  have hBridge8 : q11EdgeS002G034082F04LogP6 = N3.frac (275689058912144924712670834759810599869219607093688673421253079640506489539439138694607066853124224992602410961330954265384101950577779361) (2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815478959143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815478959142 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914990586919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914990586918 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284032668633 : Int) * 1 < (0 : Int) * 1914990586919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284032668632 rfl
  have hBridge16 : q11EdgeS002G034082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082F04LogY) = N3.frac (284032668633) (1914990586919) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284032668633) (1914990586919))
  have hInt18 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284032668633 : Int) * (36748920331118574058656437544584554701913722313547595653324317572590961970120820740730191449218519895451439050982198092655956 : Int) * (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 : Int) = (-10437893911029118583833833830293244989298522380839442362874537037976587624510031924425812074354533908271476391910622664033313781421828148 : Int) * 1914990586919 * 36477840914092446750575889976060765586145093960925881913195472369034233724424330792628226241833997151271126793375481691234055 := rfl
  have hBridge22 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0) = N3.frac (-10437893911029118583833833830293244989298522380839442362874537037976587624510031924425812074354533908271476391910622664033313781421828148) (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10437893911029118583833833830293244989298522380839442362874537037976587624510031924425812074354533908271476391910622664033313781421828148 : Int) * (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 : Int) = (-20875787822058237167667667660586489978597044761678884725749074075953175249020063848851624148709067816542952783821245328066627562843656296 : Int) * 1 * 69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) = N3.frac (-20875787822058237167667667660586489978597044761678884725749074075953175249020063848851624148709067816542952783821245328066627562843656296) (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4657644807559675608024287773886023639032966562036352250605967497923947166950224512864160486198067146046482652973224638983948668705422505616493266302813536858759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284032668633 : Int) * (275689058912144924712670834759810599869219607093688673421253079640506489539439138694607066853124224992602410961330954265384101950577779361 : Int) * (4657644807559675608024287773886023639032966562036352250605967497923947166950224512864160486198067146046482652973224638983948668705422505616493266302813536858759 : Int) = (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513 : Int) * 1914990586919 * 2432202455393418603216953922680872638028333684815468640774065829821567942341938788962756153800379173615391440060415997036356379993719192310570099361 := rfl
  have hBridge32 : ((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) = N3.frac (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513) (4657644807559675608024287773886023639032966562036352250605967497923947166950224512864160486198067146046482652973224638983948668705422505616493266302813536858759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914990586919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284032668633 : Int) * (-284032668633 : Int) * (3667188947988376093912561 : Int) = (80674556850783582088689 : Int) * 1914990586919 * 1914990586919 := rfl
  have hBridge37 : (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) = N3.frac (80674556850783582088689) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082F04LogY ^ 2) = (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogY) := pow_two q11EdgeS002G034082F04LogY
  have hBridge39 : (q11EdgeS002G034082F04LogY ^ 2) = N3.frac (80674556850783582088689) (3667188947988376093912561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3667188947988376093912561 - (80674556850783582088689 : Int) * 1) * (3667188947988376093912561 : Int) = (3586514391137592511823872 : Int) * 1 * 3667188947988376093912561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2)) = N3.frac (3586514391137592511823872) (3667188947988376093912561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4657644807559675608024287773886023639032966562036352250605967497923947166950224512864160486198067146046482652973224638983948668705422505616493266302813536858759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3667188947988376093912561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4555181194108738409662637892581006522455733373682687081370503030743916452525172814649068198782883244612064843994006421814175963080774405273273503039286849568768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3586514391137592511823872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513 : Int) * 3667188947988376093912561 * (4555181194108738409662637892581006522455733373682687081370503030743916452525172814649068198782883244612064843994006421814175963080774405273273503039286849568768 : Int) = (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513 : Int) * 4657644807559675608024287773886023639032966562036352250605967497923947166950224512864160486198067146046482652973224638983948668705422505616493266302813536858759 * (3586514391137592511823872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))) = N3.frac (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513) (4555181194108738409662637892581006522455733373682687081370503030743916452525172814649068198782883244612064843994006421814175963080774405273273503039286849568768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4555181194108738409662637892581006522455733373682687081370503030743916452525172814649068198782883244612064843994006421814175963080774405273273503039286849568768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513 : Int) * (2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384 : Int) = (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513 : Int) * 1 * 4555181194108738409662637892581006522455733373682687081370503030743916452525172814649068198782883244612064843994006421814175963080774405273273503039286849568768 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2)))) = N3.frac (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513) (2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G034082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G034082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G034082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G034082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((101934869893 : Int) * 1099511627776 - (815478959143 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G034082F04LogUp - q11EdgeS002G034082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815478959143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815478959143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815478959143 : Int) = (1 : Int) * 1099511627776 * (815478959143 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082F04LogUp - q11EdgeS002G034082F04LogDown) / q11EdgeS002G034082F04LogDown) = N3.frac (1) (815478959143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20875787822058237167667667660586489978597044761678884725749074075953175249020063848851624148709067816542952783821245328066627562843656296 : Int) * 2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384 - (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513 : Int) * 69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545) * (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) = (-37435656729380141913700708654693490330590458327980576172544467821654005995185556067762594924689730782478068793696521597631191543384860272078777748968838499542271 : Int) * 69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 * 2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) = N3.frac (-37435656729380141913700708654693490330590458327980576172544467821654005995185556067762594924689730782478068793696521597631191543384860272078777748968838499542271) (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37435656729380141913700708654693490330590458327980576172544467821654005995185556067762594924689730782478068793696521597631191543384860272078777748968838499542271 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120) * (11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 : Int) = (46113696912821365417907149446616294690203365184440453455808407536041164263840516106412107671149966065952742185896256374426720625579246537359034791343310071966303618135650976049 : Int) * 125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) + ((q11EdgeS002G034082F04LogK : Rat) * L2.lo)) = N3.frac (46113696912821365417907149446616294690203365184440453455808407536041164263840516106412107671149966065952742185896256374426720625579246537359034791343310071966303618135650976049) (11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20875787822058237167667667660586489978597044761678884725749074075953175249020063848851624148709067816542952783821245328066627562843656296 : Int) * 2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384 + (78304699115736874860186767945736782258495005797948131163524130389162738507641597665516257203633511078108777468896601909505520571794747348135899483513 : Int) * 69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545) * (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) = (-37435656720766625010969652420072945856559412279546125534770173393666351652377654831922019181482942490078382575104556076052565333339253009181355540673889556355841 : Int) * 69854721981615806061110077946507374349420470538925857057607884242750314601138772529978931449415603835680469124944580125040641721850326545 * 2277590597054369204831318946290503261227866686841343540685251515371958226262586407324534099391441622306032421997003210907087981540387202636636751519643424784384 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) = N3.frac (-37435656720766625010969652420072945856559412279546125534770173393666351652377654831922019181482942490078382575104556076052565333339253009181355540673889556355841) (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815478959143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37435656720766625010969652420072945856559412279546125534770173393666351652377654831922019181482942490078382575104556076052565333339253009181355540673889556355841 : Int) * 815478959143 + (1 : Int) * 125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120) * (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) = (-37435656720613012852821959773535142919094447154296287353641152951538378967160699272853550797547535032724518435949950112380207082101108421985860996741629372128001 : Int) * 125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 * 815478959143 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) + ((q11EdgeS002G034082F04LogUp - q11EdgeS002G034082F04LogDown) / q11EdgeS002G034082F04LogDown)) = N3.frac (-37435656720613012852821959773535142919094447154296287353641152951538378967160699272853550797547535032724518435949950112380207082101108421985860996741629372128001) (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37435656720613012852821959773535142919094447154296287353641152951538378967160699272853550797547535032724518435949950112380207082101108421985860996741629372128001 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120) * (11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 : Int) = (46113696913657463999376719013170010324462622160182808315647704914273478411451274868293153045239097351064231158612182279712744257680568988921177715283543007326674266329151717071 : Int) * 125267482837990306265722542045977679367532667776273894737688833345457702444442252402849375466529289226831783209835176599889838984721296145015021333580388363141120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) + ((q11EdgeS002G034082F04LogUp - q11EdgeS002G034082F04LogDown) / q11EdgeS002G034082F04LogDown)) + ((q11EdgeS002G034082F04LogK : Rat) * L2.hi)) = N3.frac (46113696913657463999376719013170010324462622160182808315647704914273478411451274868293153045239097351064231158612182279712744257680568988921177715283543007326674266329151717071) (11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244155915264 : Int) * 11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 ≤ (46113696912821365417907149446616294690203365184440453455808407536041164263840516106412107671149966065952742185896256374426720625579246537359034791343310071966303618135650976049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5061123578593789721721631062618154752690175548003974620108829585279850855698707599447045072742353366349669173776056475529498136999430917378058210792736230167919053039179137024 rfl
  have hInt115 : (46113696912821365417907149446616294690203365184440453455808407536041164263840516106412107671149966065952742185896256374426720625579246537359034791343310071966303618135650976049 : Int) * 1099511627776 < ((4244155915264 : Int)+1) * 11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6885314527751416182831071082574723910137570631221364767564437144595494607524010868537094891030352591714580171033969369033970699281515446549308173101267481832080946960820862975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) + ((q11EdgeS002G034082F04LogK : Rat) * L2.lo))) = N3.frac (4244155915264) 1099511627776 := root129_rdn_cert (4244155915264 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244155915342 : Int)-1) * 11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 < (46113696913657463999376719013170010324462622160182808315647704914273478411451274868293153045239097351064231158612182279712744257680568988921177715283543007326674266329151717071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4485501682823919402710209448182407109713257676983031881608169307777557713831964509923860464943988625364213383446313038271213822713241215256521145642170964096152638000616964095 rfl
  have hInt119 : (46113696913657463999376719013170010324462622160182808315647704914273478411451274868293153045239097351064231158612182279712744257680568988921177715283543007326674266329151717071 : Int) * 1099511627776 ≤ (4244155915342 : Int) * 11946438106345205904552702145192878662827746179225339387673266729875345463222718467984139963772705958064249344810025844563468836280946363927366383894003712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7460936423521286501842492697010471553114488502242307506065097422097787749390753958060279498828717332700035961363712806292255013567705148670845238251832747903847361999383035904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) + ((q11EdgeS002G034082F04LogUp - q11EdgeS002G034082F04LogDown) / q11EdgeS002G034082F04LogDown)) + ((q11EdgeS002G034082F04LogK : Rat) * L2.hi))) = N3.frac (4244155915342) 1099511627776 := root129_rup_cert (4244155915342 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082F04LogPositive.lo = N3.frac (4144683511) (1073741824) := rfl
  have hBridge122 : q11EdgeS002G034082F04LogPositive.hi = N3.frac (2122077957671) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244155915264 : Int) * 1073741824 = (4144683511 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) + ((q11EdgeS002G034082F04LogK : Rat) * L2.lo))) = q11EdgeS002G034082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244155915342 : Int) * 549755813888 = (2122077957671 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082F04LogY * q11EdgeS002G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F04LogY) * q11EdgeS002G034082F04LogP6) / ((1 : Rat) - (q11EdgeS002G034082F04LogY ^ 2))))) + ((q11EdgeS002G034082F04LogUp - q11EdgeS002G034082F04LogDown) / q11EdgeS002G034082F04LogDown)) + ((q11EdgeS002G034082F04LogK : Rat) * L2.hi))) = q11EdgeS002G034082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082F04LogValue : QI := ⟨((4144683511 : Rat) / 1073741824), ((2122077957671 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082F04LogValue_exact : logI q11EdgeS002G034082F04LogArgument = q11EdgeS002G034082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082F04LogArgument q11EdgeS002G034082F04LogK q11EdgeS002G034082F04LogPositive q11EdgeS002G034082F04LogValue q11EdgeS002G034082F04LogK_exact q11EdgeS002G034082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F04LogArgument = N3.frac (4707610301011178396315321221420633724770921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (4707610301011178396315321221420633724770921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4707610301011178396315321221420633724770920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082F04LogPositive.lo = N3.frac (4144683511) (1073741824) := rfl
  have hBridge10 : q11EdgeS002G034082F04LogPositive.hi = N3.frac (2122077957671) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G034082F04LogValue.lo = N3.frac (4144683511) (1073741824) := rfl
  have hBridge12 : q11EdgeS002G034082F04LogValue.hi = N3.frac (2122077957671) (549755813888) := rfl
  have hInt13 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4144683511 : Int) * 1073741824 = (4144683511 : Int) * 1073741824 := rfl
  have hBridge16 : q11EdgeS002G034082F04LogPositive.lo = q11EdgeS002G034082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2122077957671 : Int) * 549755813888 = (2122077957671 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G034082F04LogPositive.hi = q11EdgeS002G034082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082F04AtanMagnitude : Rat := ((2168787731639330647661 : Rat) / 63008539912500000000)
def q11EdgeS002G034082F04AtanReduced : Rat := ((63008539912500000000 : Rat) / 2168787731639330647661)
def q11EdgeS002G034082F04AtanRatio : Rat := ((63008539912500000000 : Rat) / 2168787731639330647661)
def q11EdgeS002G034082F04AtanDown : Rat := ((7985869395 : Rat) / 274877906944)
def q11EdgeS002G034082F04AtanUp : Rat := ((31943477581 : Rat) / 1099511627776)
def q11EdgeS002G034082F04AtanIndex : Nat := 0
theorem q11EdgeS002G034082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082F04AtanArgument = q11EdgeS002G034082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082F04AtanArgument = N3.frac (2168787731639330647661) (63008539912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (0 : Int) * 63008539912500000000 ≤ (2168787731639330647661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2168787731639330647661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082F04AtanMagnitude = N3.frac (2168787731639330647661) (63008539912500000000) := rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2168787731639330647661 : Int) * 63008539912500000000 = (2168787731639330647661 : Int) * 63008539912500000000 := rfl
  have hBridge11 : q11EdgeS002G034082F04AtanArgument = q11EdgeS002G034082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082F04AtanMagnitude = q11EdgeS002G034082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G034082F04AtanMagnitude = N3.frac (2168787731639330647661) (63008539912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (1 : Int) * 63008539912500000000 < (2168787731639330647661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105779191726830647660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63008539912500000000 * (2168787731639330647661 : Int) = (63008539912500000000 : Int) * 1 * (2168787731639330647661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082F04AtanMagnitude) = N3.frac (63008539912500000000) (2168787731639330647661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082F04AtanReduced = N3.frac (63008539912500000000) (2168787731639330647661) := rfl
  have hInt14 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63008539912500000000 : Int) * 2168787731639330647661 = (63008539912500000000 : Int) * 2168787731639330647661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082F04AtanMagnitude) = q11EdgeS002G034082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082F04AtanIndex_exact : atIdx q11EdgeS002G034082F04AtanReduced = q11EdgeS002G034082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G034082F04AtanReduced = N3.frac (63008539912500000000) (2168787731639330647661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2168787731639330647661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2168787731639330647660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63008539912500000000 : Int) * 8 < (1 : Int) * 2168787731639330647661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1664719412339330647660 rfl
  have hBridge13 : q11EdgeS002G034082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082F04AtanIndex]
theorem q11EdgeS002G034082F04AtanRatio_exact : (q11EdgeS002G034082F04AtanReduced - (q11EdgeS002G034082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082F04AtanReduced * ((q11EdgeS002G034082F04AtanIndex : Rat) / 4)) = q11EdgeS002G034082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G034082F04AtanReduced = N3.frac (63008539912500000000) (2168787731639330647661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63008539912500000000 : Int) * 1 - (0 : Int) * 2168787731639330647661) * (2168787731639330647661 : Int) = (63008539912500000000 : Int) * 2168787731639330647661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082F04AtanReduced - ((q11EdgeS002G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (63008539912500000000) (2168787731639330647661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63008539912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2168787731639330647661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082F04AtanReduced * ((q11EdgeS002G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082F04AtanReduced * ((q11EdgeS002G034082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63008539912500000000 : Int) * 1 * (2168787731639330647661 : Int) = (63008539912500000000 : Int) * 2168787731639330647661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082F04AtanReduced - ((q11EdgeS002G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082F04AtanReduced * ((q11EdgeS002G034082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63008539912500000000) (2168787731639330647661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082F04AtanRatio = N3.frac (63008539912500000000) (2168787731639330647661) := rfl
  have hInt35 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2168787731639330647661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63008539912500000000 : Int) * 2168787731639330647661 = (63008539912500000000 : Int) * 2168787731639330647661 := rfl
  have hBridge38 : ((q11EdgeS002G034082F04AtanReduced - ((q11EdgeS002G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082F04AtanReduced * ((q11EdgeS002G034082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082F04AtanDown_exact : rdn q11EdgeS002G034082F04AtanRatio = q11EdgeS002G034082F04AtanDown := by
  have hBridge1 : q11EdgeS002G034082F04AtanRatio = N3.frac (63008539912500000000) (2168787731639330647661) := rfl
  have hInt2 : 0 < (2168787731639330647661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31943477580 : Int) * 2168787731639330647661 ≤ (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1581924419833967059620 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 < ((31943477580 : Int)+1) * 2168787731639330647661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586863311805363588040 rfl
  have hBridge5 : (rdn q11EdgeS002G034082F04AtanRatio) = N3.frac (31943477580) 1099511627776 := root129_rdn_cert (31943477580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31943477580 : Int) * 274877906944 = (7985869395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082F04AtanRatio) = q11EdgeS002G034082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082F04AtanUp_exact : rup q11EdgeS002G034082F04AtanRatio = q11EdgeS002G034082F04AtanUp := by
  have hBridge1 : q11EdgeS002G034082F04AtanRatio = N3.frac (63008539912500000000) (2168787731639330647661) := rfl
  have hInt2 : 0 < (2168787731639330647661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31943477581 : Int)-1) * 2168787731639330647661 < (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581924419833967059619 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 ≤ (31943477581 : Int) * 2168787731639330647661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586863311805363588041 rfl
  have hBridge5 : (rup q11EdgeS002G034082F04AtanRatio) = N3.frac (31943477581) 1099511627776 := root129_rup_cert (31943477581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082F04AtanUp = N3.frac (31943477581) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31943477581 : Int) * 1099511627776 = (31943477581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082F04AtanRatio) = q11EdgeS002G034082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082F04AtanH0 : Rat := ((27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511 : Rat) / (11 * 2 ^ 380))
def q11EdgeS002G034082F04AtanH1 : Rat := ((358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211 : Rat) / (33 * 2 ^ 304))
def q11EdgeS002G034082F04AtanH2 : Rat := ((4742091815906604098484792245849152954772840125168250987679891823817891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS002G034082F04AtanH3 : Rat := ((62757700845195647688683970728353234921771712631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G034082F04AtanH4 : Rat := ((830562533995111578616271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G034082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082F04AtanP1 : Rat := ((63774109993997666025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G034082F04AtanP2 : Rat := ((4067137105526512985679253513147439300625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G034082F04AtanP3 : Rat := ((259378049128517131835652189108129968361778834651608323765625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G034082F04AtanP4 : Rat := ((16541604235150582025918067108135993245633749738929900726079327038618789125390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G034082F04AtanP5 : Rat := ((1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G034082F04AtanP6 : Rat := ((67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G034082F04AtanH6_exact : hsum (-q11EdgeS002G034082F04AtanDown ^ 2) 6 0 = q11EdgeS002G034082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge8 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (-63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082F04AtanH5_exact : hsum (-q11EdgeS002G034082F04AtanDown ^ 2) 5 1 = q11EdgeS002G034082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge8 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (-63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-63774109993997666025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH6)) = q11EdgeS002G034082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F04AtanDown ^ 2) 5 0 q11EdgeS002G034082F04AtanH6 q11EdgeS002G034082F04AtanH5 q11EdgeS002G034082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91eb366860889046 : q11EdgeS002G034082F04AtanH4 = N3.frac (830562533995111578616271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanH4_exact : hsum (-q11EdgeS002G034082F04AtanDown ^ 2) 4 2 = q11EdgeS002G034082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge8 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (-63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F04AtanH4 = N3.frac (830562533995111578616271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_91eb366860889046
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63774109993997666025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-63774109993997666025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH5) = N3.frac (-63774109993997666025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-63774109993997666025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830562533995111578616271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH5)) = N3.frac (830562533995111578616271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830562533995111578616271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830562533995111578616271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH5)) = q11EdgeS002G034082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F04AtanDown ^ 2) 4 1 q11EdgeS002G034082F04AtanH5 q11EdgeS002G034082F04AtanH4 q11EdgeS002G034082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d542cb516904dadf : q11EdgeS002G034082F04AtanH3 = N3.frac (62757700845195647688683970728353234921771712631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanH3_exact : hsum (-q11EdgeS002G034082F04AtanDown ^ 2) 3 3 = q11EdgeS002G034082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge8 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (-63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F04AtanH3 = N3.frac (62757700845195647688683970728353234921771712631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d542cb516904dadf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F04AtanH4 = N3.frac (830562533995111578616271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_91eb366860889046
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63774109993997666025 : Int) * (830562533995111578616271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-5885376266655296840087418203507297009876975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH4) = N3.frac (-5885376266655296840087418203507297009876975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-5885376266655296840087418203507297009876975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62757700845195647688683970728353234921771712631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH4)) = N3.frac (62757700845195647688683970728353234921771712631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62757700845195647688683970728353234921771712631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62757700845195647688683970728353234921771712631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH4)) = q11EdgeS002G034082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F04AtanDown ^ 2) 3 2 q11EdgeS002G034082F04AtanH4 q11EdgeS002G034082F04AtanH3 q11EdgeS002G034082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4cadb9d5cda1dcc4 : q11EdgeS002G034082F04AtanH2 = N3.frac (4742091815906604098484792245849152954772840125168250987679891823817891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanH2_exact : hsum (-q11EdgeS002G034082F04AtanDown ^ 2) 2 4 = q11EdgeS002G034082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge8 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (-63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F04AtanH2 = N3.frac (4742091815906604098484792245849152954772840125168250987679891823817891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4cadb9d5cda1dcc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F04AtanH3 = N3.frac (62757700845195647688683970728353234921771712631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d542cb516904dadf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63774109993997666025 : Int) * (62757700845195647688683970728353234921771712631 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-571759502381701075320481893260408757459458639777953798868716008825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH3) = N3.frac (-571759502381701075320481893260408757459458639777953798868716008825) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-571759502381701075320481893260408757459458639777953798868716008825 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4742091815906604098484792245849152954772840125168250987679891823817891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH3)) = N3.frac (4742091815906604098484792245849152954772840125168250987679891823817891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4742091815906604098484792245849152954772840125168250987679891823817891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4742091815906604098484792245849152954772840125168250987679891823817891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH3)) = q11EdgeS002G034082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F04AtanDown ^ 2) 2 3 q11EdgeS002G034082F04AtanH3 q11EdgeS002G034082F04AtanH2 q11EdgeS002G034082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_25542371df2ffb3c : q11EdgeS002G034082F04AtanH1 = N3.frac (358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211) (((33 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanH1_exact : hsum (-q11EdgeS002G034082F04AtanDown ^ 2) 1 5 = q11EdgeS002G034082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge8 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (-63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F04AtanH1 = N3.frac (358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_25542371df2ffb3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F04AtanH2 = N3.frac (4742091815906604098484792245849152954772840125168250987679891823817891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4cadb9d5cda1dcc4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63774109993997666025 : Int) * (4742091815906604098484792245849152954772840125168250987679891823817891 : Int) * (((11 * 2 ^ 304 : Nat) : Int) : Int) = (-60484537013852780136806863761344281885286241529897830061073084093116895896716631727570655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH2) = N3.frac (-60484537013852780136806863761344281885286241529897830061073084093116895896716631727570655) (((11 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 304 : Nat) : Int) + (-60484537013852780136806863761344281885286241529897830061073084093116895896716631727570655 : Int) * 3) * (((33 * 2 ^ 304 : Nat) : Int) : Int) = (358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211 : Int) * 3 * ((11 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH2)) = N3.frac (358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211) (((33 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211 : Int) * ((33 * 2 ^ 304 : Nat) : Int) = (358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211 : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH2)) = q11EdgeS002G034082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F04AtanDown ^ 2) 1 4 q11EdgeS002G034082F04AtanH2 q11EdgeS002G034082F04AtanH1 q11EdgeS002G034082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aa6989a9bc584d91 : q11EdgeS002G034082F04AtanH0 = N3.frac (27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511) (((11 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanH0_exact : hsum (-q11EdgeS002G034082F04AtanDown ^ 2) 0 6 = q11EdgeS002G034082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge8 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (-63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F04AtanH0 = N3.frac (27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aa6989a9bc584d91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F04AtanH1 = N3.frac (358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_25542371df2ffb3c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63774109993997666025 : Int) * (358336878223827992842836020568766523499402578560615086621777499834091758070657110393095226211 : Int) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (-7617538495584051139326638890572722450784926283855069404126593379538962155715582835918804190855798709434468060425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH1) = N3.frac (-7617538495584051139326638890572722450784926283855069404126593379538962155715582835918804190855798709434468060425) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 380 : Nat) : Int) + (-7617538495584051139326638890572722450784926283855069404126593379538962155715582835918804190855798709434468060425 : Int) * 1) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511 : Int) * 1 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH1)) = N3.frac (27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511 : Int) * ((11 * 2 ^ 380 : Nat) : Int) = (27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511 : Int) * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082F04AtanDown ^ 2)) * q11EdgeS002G034082F04AtanH1)) = q11EdgeS002G034082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F04AtanDown ^ 2) 0 5 q11EdgeS002G034082F04AtanH1 q11EdgeS002G034082F04AtanH0 q11EdgeS002G034082F04AtanH1_exact hBridge33
theorem q11EdgeS002G034082F04AtanP0_exact : (q11EdgeS002G034082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_234070cf5b85f15c : q11EdgeS002G034082F04AtanP1 = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanP1_exact : (q11EdgeS002G034082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G034082F04AtanP1 = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_234070cf5b85f15c
  have hBridge2 : q11EdgeS002G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge10 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (63774109993997666025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F04AtanP0 * (q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63774109993997666025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (63774109993997666025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F04AtanP0 * (q11EdgeS002G034082F04AtanDown ^ 2)) = q11EdgeS002G034082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04AtanDown ^ 2) 0 q11EdgeS002G034082F04AtanP0 q11EdgeS002G034082F04AtanP1 q11EdgeS002G034082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_015c8ec9afb316e2 : q11EdgeS002G034082F04AtanP2 = N3.frac (4067137105526512985679253513147439300625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanP2_exact : (q11EdgeS002G034082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G034082F04AtanP2 = N3.frac (4067137105526512985679253513147439300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_015c8ec9afb316e2
  have hBridge2 : q11EdgeS002G034082F04AtanP1 = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_234070cf5b85f15c
  have hBridge3 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge10 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63774109993997666025 : Int) * (63774109993997666025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4067137105526512985679253513147439300625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F04AtanP1 * (q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (4067137105526512985679253513147439300625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4067137105526512985679253513147439300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4067137105526512985679253513147439300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F04AtanP1 * (q11EdgeS002G034082F04AtanDown ^ 2)) = q11EdgeS002G034082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04AtanDown ^ 2) 1 q11EdgeS002G034082F04AtanP1 q11EdgeS002G034082F04AtanP2 q11EdgeS002G034082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c23c53516b82ea9 : q11EdgeS002G034082F04AtanP3 = N3.frac (259378049128517131835652189108129968361778834651608323765625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanP3_exact : (q11EdgeS002G034082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G034082F04AtanP3 = N3.frac (259378049128517131835652189108129968361778834651608323765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6c23c53516b82ea9
  have hBridge2 : q11EdgeS002G034082F04AtanP2 = N3.frac (4067137105526512985679253513147439300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_015c8ec9afb316e2
  have hBridge3 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge10 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4067137105526512985679253513147439300625 : Int) * (63774109993997666025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (259378049128517131835652189108129968361778834651608323765625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F04AtanP2 * (q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (259378049128517131835652189108129968361778834651608323765625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259378049128517131835652189108129968361778834651608323765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (259378049128517131835652189108129968361778834651608323765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F04AtanP2 * (q11EdgeS002G034082F04AtanDown ^ 2)) = q11EdgeS002G034082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04AtanDown ^ 2) 2 q11EdgeS002G034082F04AtanP2 q11EdgeS002G034082F04AtanP3 q11EdgeS002G034082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_218f03afb96bc016 : q11EdgeS002G034082F04AtanP4 = N3.frac (16541604235150582025918067108135993245633749738929900726079327038618789125390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanP4_exact : (q11EdgeS002G034082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G034082F04AtanP4 = N3.frac (16541604235150582025918067108135993245633749738929900726079327038618789125390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_218f03afb96bc016
  have hBridge2 : q11EdgeS002G034082F04AtanP3 = N3.frac (259378049128517131835652189108129968361778834651608323765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6c23c53516b82ea9
  have hBridge3 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge10 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259378049128517131835652189108129968361778834651608323765625 : Int) * (63774109993997666025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (16541604235150582025918067108135993245633749738929900726079327038618789125390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F04AtanP3 * (q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (16541604235150582025918067108135993245633749738929900726079327038618789125390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16541604235150582025918067108135993245633749738929900726079327038618789125390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (16541604235150582025918067108135993245633749738929900726079327038618789125390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F04AtanP3 * (q11EdgeS002G034082F04AtanDown ^ 2)) = q11EdgeS002G034082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04AtanDown ^ 2) 3 q11EdgeS002G034082F04AtanP3 q11EdgeS002G034082F04AtanP4 q11EdgeS002G034082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e88253d91c72a5b1 : q11EdgeS002G034082F04AtanP5 = N3.frac (1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanP5_exact : (q11EdgeS002G034082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G034082F04AtanP5 = N3.frac (1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e88253d91c72a5b1
  have hBridge2 : q11EdgeS002G034082F04AtanP4 = N3.frac (16541604235150582025918067108135993245633749738929900726079327038618789125390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_218f03afb96bc016
  have hBridge3 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge10 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16541604235150582025918067108135993245633749738929900726079327038618789125390625 : Int) * (63774109993997666025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F04AtanP4 * (q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F04AtanP4 * (q11EdgeS002G034082F04AtanDown ^ 2)) = q11EdgeS002G034082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04AtanDown ^ 2) 4 q11EdgeS002G034082F04AtanP4 q11EdgeS002G034082F04AtanP5 q11EdgeS002G034082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ef9a5b351c562c5 : q11EdgeS002G034082F04AtanP6 = N3.frac (67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanP6_exact : (q11EdgeS002G034082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G034082F04AtanP6 = N3.frac (67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9ef9a5b351c562c5
  have hBridge2 : q11EdgeS002G034082F04AtanP5 = N3.frac (1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e88253d91c72a5b1
  have hBridge3 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7985869395 : Int) * (7985869395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (63774109993997666025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F04AtanDown ^ 2) = (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanDown) := pow_two q11EdgeS002G034082F04AtanDown
  have hBridge10 : (q11EdgeS002G034082F04AtanDown ^ 2) = N3.frac (63774109993997666025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1054926087969670851583273435006454383436809104384348794729436548015325792520427816678057316416015625 : Int) * (63774109993997666025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F04AtanP5 * (q11EdgeS002G034082F04AtanDown ^ 2)) = N3.frac (67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F04AtanP5 * (q11EdgeS002G034082F04AtanDown ^ 2)) = q11EdgeS002G034082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F04AtanDown ^ 2) 5 q11EdgeS002G034082F04AtanP5 q11EdgeS002G034082F04AtanP6 q11EdgeS002G034082F04AtanP5_exact hBridge19
def q11EdgeS002G034082F04AtanSeries : QI := ⟨((212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Rat) / (143 * 2 ^ 494)), ((212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Rat) / (143 * 2 ^ 494))⟩
def q11EdgeS002G034082F04AtanShifted : QI := ⟨((212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Rat) / (143 * 2 ^ 494)), ((212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Rat) / (143 * 2 ^ 494))⟩
def q11EdgeS002G034082F04AtanPositive : QI := ⟨((1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751 : Rat) / (13637542724609375 * 2 ^ 494)), ((1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS002G034082F04AtanValue : QI := ⟨((1695174331275 : Rat) / 1099511627776), ((1695174331277 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c596bdd2900e969f : q11EdgeS002G034082F04AtanSeries.lo = N3.frac (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_988f222175b1457d : q11EdgeS002G034082F04AtanSeries.hi = N3.frac (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanSeries_exact : atser q11EdgeS002G034082F04AtanRatio = q11EdgeS002G034082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082F04AtanRatio q11EdgeS002G034082F04AtanDown q11EdgeS002G034082F04AtanUp q11EdgeS002G034082F04AtanH0 q11EdgeS002G034082F04AtanP6 q11EdgeS002G034082F04AtanSeries
    q11EdgeS002G034082F04AtanDown_exact q11EdgeS002G034082F04AtanUp_exact q11EdgeS002G034082F04AtanH0_exact q11EdgeS002G034082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F04AtanDown = N3.frac (7985869395) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G034082F04AtanUp = N3.frac (31943477581) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082F04AtanH0 = N3.frac (27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aa6989a9bc584d91
  have hBridge7 : q11EdgeS002G034082F04AtanP6 = N3.frac (67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9ef9a5b351c562c5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7985869395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7985869395 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (7985869395 : Int) * (27081261721525620407302513429958161768541535822161139514810325122039394755748616712511389246042523704345122275275511 : Int) * (((11 * 2 ^ 418 : Nat) : Int) : Int) = (216267419159916464719064576506879360197854924708492806809648924622094042564256378518030216968903114919091740495655468487885845 : Int) * 274877906944 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanH0) = N3.frac (216267419159916464719064576506879360197854924708492806809648924622094042564256378518030216968903114919091740495655468487885845) (((11 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7985869395 : Int) * (67276972369715446853731160082154007878627046382018505760607008422294870853275832002747097117838011163147574179931640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (537265114635571211887960712857919377194516604321407063477262705182111844812653002283899598798435281915448564512008312059326171875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanP6) = N3.frac (537265114635571211887960712857919377194516604321407063477262705182111844812653002283899598798435281915448564512008312059326171875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (537265114635571211887960712857919377194516604321407063477262705182111844812653002283899598798435281915448564512008312059326171875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (537265114635571211887960712857919377194516604321407063477262705182111844812653002283899598798435281915448564512008312059326171875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanP6) / (13 : Rat)) = N3.frac (537265114635571211887960712857919377194516604321407063477262705182111844812653002283899598798435281915448564512008312059326171875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((216267419159916464719064576506879360197854924708492806809648924622094042564256378518030216968903114919091740495655468487885845 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (537265114635571211887960712857919377194516604321407063477262705182111844812653002283899598798435281915448564512008312059326171875 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanH0) - ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanP6) / (13 : Rat))) = N3.frac (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((216267419159916464719064576506879360197854924708492806809648924622094042564256378518030216968903114919091740495655468487885845 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (537265114635571211887960712857919377194516604321407063477262705182111844812653002283899598798435281915448564512008312059326171875 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (212429154408122087672801161000519433512328363889755186875761098535345178209698880111270043668973247894160649754516667052590554788813131522406522779585 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanH0) + ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanP6) / (13 : Rat))) = N3.frac (212429154408122087672801161000519433512328363889755186875761098535345178209698880111270043668973247894160649754516667052590554788813131522406522779585) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31943477581 : Int) * 274877906944 - (7985869395 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G034082F04AtanUp - q11EdgeS002G034082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((212429154408122087672801161000519433512328363889755186875761098535345178209698880111270043668973247894160649754516667052590554788813131522406522779585 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 494 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Int) * ((143 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanH0) + ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G034082F04AtanUp - q11EdgeS002G034082F04AtanDown)) = N3.frac (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082F04AtanSeries.lo = N3.frac (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c596bdd2900e969f
  have hBridge52 : q11EdgeS002G034082F04AtanSeries.hi = N3.frac (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_988f222175b1457d
  have hInt53 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanH0) - ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanP6) / (13 : Rat))) = q11EdgeS002G034082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanH0) + ((q11EdgeS002G034082F04AtanDown * q11EdgeS002G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G034082F04AtanUp - q11EdgeS002G034082F04AtanDown)) = q11EdgeS002G034082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6c8dd4ad05afebed : q11EdgeS002G034082F04AtanShifted.lo = N3.frac (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0411ff15cc9f0c6a : q11EdgeS002G034082F04AtanShifted.hi = N3.frac (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanShifted_exact : atanS q11EdgeS002G034082F04AtanReduced = q11EdgeS002G034082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082F04AtanReduced q11EdgeS002G034082F04AtanRatio q11EdgeS002G034082F04AtanIndex q11EdgeS002G034082F04AtanSeries q11EdgeS002G034082F04AtanShifted
    q11EdgeS002G034082F04AtanIndex_exact q11EdgeS002G034082F04AtanRatio_exact q11EdgeS002G034082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F04AtanSeries.lo = N3.frac (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c596bdd2900e969f
  have hBridge5 : q11EdgeS002G034082F04AtanSeries.hi = N3.frac (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_988f222175b1457d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Int) * 1) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Int) * 1 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082F04AtanSeries.lo) = N3.frac (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Int) * 1) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Int) * 1 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082F04AtanSeries.hi) = N3.frac (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082F04AtanShifted.lo = N3.frac (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c8dd4ad05afebed
  have hBridge17 : q11EdgeS002G034082F04AtanShifted.hi = N3.frac (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0411ff15cc9f0c6a
  have hInt18 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082F04AtanSeries.lo) = q11EdgeS002G034082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082F04AtanSeries.hi) = q11EdgeS002G034082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d71fd9878da4145b : q11EdgeS002G034082F04AtanPositive.lo = N3.frac (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7626fb2d19e5893 : q11EdgeS002G034082F04AtanPositive.hi = N3.frac (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F04AtanPositive_exact : atanP q11EdgeS002G034082F04AtanMagnitude = q11EdgeS002G034082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082F04AtanMagnitude q11EdgeS002G034082F04AtanReduced q11EdgeS002G034082F04AtanShifted q11EdgeS002G034082F04AtanPositive
    q11EdgeS002G034082F04AtanReduced_exact q11EdgeS002G034082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F04AtanMagnitude = N3.frac (2168787731639330647661) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (1 : Int) * 63008539912500000000 < (2168787731639330647661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105779191726830647660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082F04AtanShifted.lo = N3.frac (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c8dd4ad05afebed
  have hBridge24 : q11EdgeS002G034082F04AtanShifted.hi = N3.frac (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0411ff15cc9f0c6a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 494 : Nat) : Int) - (212429154414774115677554555262826845002119381388159712608771433423041376512600090876083861463254548390293013906528765650331102849260840196511604111297 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751 : Int) * 100000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082F04AtanShifted.hi) = N3.frac (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 494 : Nat) : Int) - (212429154408122087660981328478536866850793228206880960577481733240274222813199100597263583083094881843914858580951090850450686369548948657101346998335 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057 : Int) * 200000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082F04AtanShifted.lo) = N3.frac (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082F04AtanPositive.lo = N3.frac (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d71fd9878da4145b
  have hBridge46 : q11EdgeS002G034082F04AtanPositive.hi = N3.frac (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7626fb2d19e5893
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082F04AtanShifted.hi) = q11EdgeS002G034082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082F04AtanShifted.lo) = q11EdgeS002G034082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082F04AtanValue_exact : atanI q11EdgeS002G034082F04AtanArgument = q11EdgeS002G034082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082F04AtanArgument q11EdgeS002G034082F04AtanMagnitude q11EdgeS002G034082F04AtanPositive q11EdgeS002G034082F04AtanValue
    q11EdgeS002G034082F04AtanMagnitude_exact q11EdgeS002G034082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F04AtanArgument = N3.frac (2168787731639330647661) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (0 : Int) * 63008539912500000000 ≤ (2168787731639330647661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2168787731639330647661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082F04AtanPositive.lo = N3.frac (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d71fd9878da4145b
  have hBridge10 : q11EdgeS002G034082F04AtanPositive.hi = N3.frac (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7626fb2d19e5893
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1695174331275 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 323025422209765790496295956049549079374253222594668810324803597679994664543363828714952197329349587958057963435893874647032715785648849174548396440815634576127819776 rfl
  have hInt13 : (1075396263559674096143766937012499265131740349675615466647133898966452703548579928865622948227892138746610052527051648585529635449989553556127036284371036960183860751 : Int) * 1099511627776 < ((1695174331275 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 374490269501463723703029674982361517066449174907035681195289285486299333349177552030678697573899399347965866486545417656168941280192127073575814759184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS002G034082F04AtanPositive.lo) = N3.frac (1695174331275) 1099511627776 := root129_rdn_cert (1695174331275 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1695174331277 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 323025427283798129116917908496306872241677686548225809378660316292948517815672182845785988644938709795062106928744452848203707546846459658765115445495658191867871231 rfl
  have hInt17 : (1075396263560308482974396584980970762486760849555979368387204241797196924105259619801880241274544755255972720410760710714125986945155328541222666563047600545037763057 : Int) * 1099511627776 ≤ (1695174331277 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 374490264427431385082407722535603724199024710953478682141432566873345480076869197899844906258310277510961722993694839454997949518994516589359095754504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS002G034082F04AtanPositive.hi) = N3.frac (1695174331277) 1099511627776 := root129_rup_cert (1695174331277 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082F04AtanValue.lo = N3.frac (1695174331275) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082F04AtanValue.hi = N3.frac (1695174331277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695174331275 : Int) * 1099511627776 = (1695174331275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082F04AtanPositive.lo) = q11EdgeS002G034082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695174331277 : Int) * 1099511627776 = (1695174331277 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082F04AtanPositive.hi) = q11EdgeS002G034082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082F04 : EV := ⟨⟨((922663191579 : Rat) / 137438953472), ((3690652766451 : Rat) / 549755813888)⟩, ⟨((4144683511 : Rat) / 2147483648), ((2122077957671 : Rat) / 1099511627776)⟩, ⟨((1695174331275 : Rat) / 1099511627776), ((1695174331277 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082F04AtU_exact : edge q11EdgeS002G034082F04U q11EdgeS002G034082Y = q11EdgeS002G034082F04 := by
  refine q11Edge082_exact q11EdgeS002G034082F04U q11EdgeS002G034082Y q11EdgeS002G034082F04LogArgument q11EdgeS002G034082F04AtanArgument q11EdgeS002G034082F04LogValue q11EdgeS002G034082F04AtanValue q11EdgeS002G034082F04
    q11EdgeS002G034082F04LogArgument_exact q11EdgeS002G034082F04AtanArgument_exact q11EdgeS002G034082F04LogValue_exact q11EdgeS002G034082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F04U = N3.frac (2168787731639330647661) (314922578426440445000) := rfl
  have hBridge5 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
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
  have hInt17 : 0 < (314922578426440445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314922578426440444999 rfl
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (2168787731639330647661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2168787731639330647661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082F04LogValue.lo = N3.frac (4144683511) (1073741824) := rfl
  have hBridge25 : q11EdgeS002G034082F04LogValue.hi = N3.frac (2122077957671) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4144683511 : Int) * (2147483648 : Int) = (4144683511 : Int) * 2 * 1073741824 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.lo) = N3.frac (4144683511) (2147483648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2122077957671 : Int) * (1099511627776 : Int) = (2122077957671 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.hi) = N3.frac (2122077957671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082F04AtanValue.lo = N3.frac (1695174331275) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082F04AtanValue.hi = N3.frac (1695174331277) (1099511627776) := rfl
  have hInt38 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4144683511 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (1997199863 : Int) * 2147483648 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.lo) - (1 : Rat)) = N3.frac (1997199863) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (676291087556778426483343360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2168787731639330647661 : Int) * (1997199863 : Int) * (676291087556778426483343360000 : Int) = (4331502560506151934920250470443 : Int) * 314922578426440445000 * 2147483648 := rfl
  have hBridge47 : (q11EdgeS002G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.lo) - (1 : Rat))) = N3.frac (4331502560506151934920250470443) (676291087556778426483343360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1695174331275 : Int) * (2164131480181690964746698752 : Int) = (667565371942414590708984375 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082F04AtanValue.lo) = N3.frac (667565371942414590708984375) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (676291087556778426483343360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1352582175113556852966686720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4331502560506151934920250470443 : Int) * 2164131480181690964746698752 + (667565371942414590708984375 : Int) * 676291087556778426483343360000) * (1352582175113556852966686720000 : Int) = (9080233478476312989033616175261 : Int) * 676291087556778426483343360000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F04AtanValue.lo)) = N3.frac (9080233478476312989033616175261) (1352582175113556852966686720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2122077957671 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022566329895 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.hi) - (1 : Rat)) = N3.frac (1022566329895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2168787731639330647661 : Int) * (1022566329895 : Int) * (69252207365814110871894360064000 : Int) = (443545862212746502442620427225119 : Int) * 314922578426440445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.hi) - (1 : Rat))) = N3.frac (443545862212746502442620427225119) (69252207365814110871894360064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1695174331277 : Int) * (2164131480181690964746698752 : Int) = (667565371943202197457890625 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082F04AtanValue.hi) = N3.frac (667565371943202197457890625) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((443545862212746502442620427225119 : Int) * 2164131480181690964746698752 + (667565371943202197457890625 : Int) * 69252207365814110871894360064000) * (69252207365814110871894360064000 : Int) = (464907954114928972761272927225119 : Int) * 69252207365814110871894360064000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F04AtanValue.hi)) = N3.frac (464907954114928972761272927225119) (69252207365814110871894360064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1352582175113556852966686720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7381305532632 : Int) * 1352582175113556852966686720000 ≤ (9080233478476312989033616175261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499693159920128922944364609536 rfl
  have hInt80 : (9080233478476312989033616175261 : Int) * 1099511627776 < ((7381305532632 : Int)+1) * 1352582175113556852966686720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852889015193427930022322110463 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F04AtanValue.lo))) = N3.frac (7381305532632) 1099511627776 := root129_rdn_cert (7381305532632 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69252207365814110871894360064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7381305532902 : Int)-1) * 69252207365814110871894360064000 < (464907954114928972761272927225119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24389124397064511511086019641343 rfl
  have hInt84 : (464907954114928972761272927225119 : Int) * 1099511627776 ≤ (7381305532902 : Int) * 69252207365814110871894360064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44863082968749599360808340422656 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F04AtanValue.hi))) = N3.frac (7381305532902) 1099511627776 := root129_rup_cert (7381305532902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082F04.g.lo = N3.frac (922663191579) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7381305532632 : Int) * 137438953472 = (922663191579 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F04AtanValue.lo))) = q11EdgeS002G034082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082F04.g.hi = N3.frac (3690652766451) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7381305532902 : Int) * 549755813888 = (3690652766451 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F04AtanValue.hi))) = q11EdgeS002G034082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082F04.l.lo = N3.frac (4144683511) (2147483648) := rfl
  have hInt97 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4144683511 : Int) * 2147483648 = (4144683511 : Int) * 2147483648 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.lo) = q11EdgeS002G034082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082F04.l.hi = N3.frac (2122077957671) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2122077957671 : Int) * 1099511627776 = (2122077957671 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F04LogValue.hi) = q11EdgeS002G034082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082F04.a.lo = N3.frac (1695174331275) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695174331275 : Int) * 1099511627776 = (1695174331275 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082F04AtanValue.lo = q11EdgeS002G034082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082F04.a.hi = N3.frac (1695174331277) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695174331277 : Int) * 1099511627776 = (1695174331277 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082F04AtanValue.hi = q11EdgeS002G034082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082F04_exact : edge (q11EdgeS002G034082X + frequencyEdge 4) q11EdgeS002G034082Y = q11EdgeS002G034082F04 := by
  rw [q11EdgeS002G034082F04U_exact]
  exact q11EdgeS002G034082F04AtU_exact

end Li2Lean.P0.Q11Data
end
