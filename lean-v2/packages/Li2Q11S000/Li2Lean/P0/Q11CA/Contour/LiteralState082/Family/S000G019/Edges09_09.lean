/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G019.Coordinates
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
def q11EdgeS000G019082F00U : Rat := ((908274455901062762301 : Rat) / 312569913953867245000)
def q11EdgeS000G019082F00LogArgument : Rat := ((825077060919082610606540993515508426814601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082F00AtanArgument : Rat := ((908274455901062762301 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082F00U_exact : q11EdgeS000G019082X + frequencyEdge 0 = q11EdgeS000G019082F00U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 2 + (1 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (908274455901062762301 : Int) * 312569913953867245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G019082X + frequencyEdge 0) = N3.frac (908274455901062762301) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082F00U = N3.frac (908274455901062762301) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908274455901062762301 : Int) * 312569913953867245000 = (908274455901062762301 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X + frequencyEdge 0) = q11EdgeS000G019082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082F00LogArgument_exact : q11EdgeS000G019082F00U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082F00LogArgument := by
  have hBridge1 : q11EdgeS000G019082F00U = N3.frac (908274455901062762301) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908274455901062762301 : Int) * (908274455901062762301 : Int) * (97699951109127973476262091083890025000000 : Int) = (824962487242371604511384743515508426814601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082F00U * q11EdgeS000G019082F00U) = N3.frac (824962487242371604511384743515508426814601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00U ^ 2) = (q11EdgeS000G019082F00U * q11EdgeS000G019082F00U) := pow_two q11EdgeS000G019082F00U
  have hBridge8 : (q11EdgeS000G019082F00U ^ 2) = N3.frac (824962487242371604511384743515508426814601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt10 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2140781882500000 : Int) * (2140781882500000 : Int) * (3907998044365118939050483643355601 : Int) = (4582947068440243806250000000000 : Int) * 62513982790773449 * 62513982790773449 := rfl
  have hBridge14 : (q11EdgeS000G019082Y * q11EdgeS000G019082Y) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G019082Y ^ 2) = (q11EdgeS000G019082Y * q11EdgeS000G019082Y) := pow_two q11EdgeS000G019082Y
  have hBridge16 : (q11EdgeS000G019082Y ^ 2) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := hBridge15.trans hBridge14
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((824962487242371604511384743515508426814601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (825077060919082610606540993515508426814601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082F00U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (825077060919082610606540993515508426814601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082F00LogArgument = N3.frac (825077060919082610606540993515508426814601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825077060919082610606540993515508426814601 : Int) * 97699951109127973476262091083890025000000 = (825077060919082610606540993515508426814601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082F00U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082F00AtanArgument_exact : q11EdgeS000G019082F00U / q11EdgeS000G019082Y = q11EdgeS000G019082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G019082F00U = N3.frac (908274455901062762301) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908274455901062762301 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (908274455901062762301 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082F00U / q11EdgeS000G019082Y) = N3.frac (908274455901062762301) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082F00AtanArgument = N3.frac (908274455901062762301) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908274455901062762301 : Int) * 10703909412500000000 = (908274455901062762301 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082F00U / q11EdgeS000G019082Y) = q11EdgeS000G019082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082F00LogK : Int := 3
def q11EdgeS000G019082F00LogDown : Rat := ((1160673331963 : Rat) / 1099511627776)
def q11EdgeS000G019082F00LogUp : Rat := ((290168332991 : Rat) / 274877906944)
def q11EdgeS000G019082F00LogY : Rat := ((61161704187 : Rat) / 2260184959739)
theorem q11EdgeS000G019082F00LogK_exact : logRed q11EdgeS000G019082F00LogArgument = q11EdgeS000G019082F00LogK := by
  have hBridge1 : q11EdgeS000G019082F00LogArgument = N3.frac (825077060919082610606540993515508426814601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (44764832663635536375408827180396910345401 : Int) * 825077060919082610606540993515508426814601 + (-378039458027898873596727126811824036282124 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082F00LogArgument.num = (825077060919082610606540993515508426814601 : Int) ∧ q11EdgeS000G019082F00LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (44764832663635536375408827180396910345401) (-378039458027898873596727126811824036282124) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 825077060919082610606540993515508426814601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (825077060919082610606540993515508426814601 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 825077060919082610606540993515508426814601 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781599608873023787810096728671120200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (825077060919082610606540993515508426814601 : Int) * 1 * (781599608873023787810096728671120200000000 : Int) = (825077060919082610606540993515508426814601 : Int) * 97699951109127973476262091083890025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082F00LogArgument / pow2z (3 : Int)) = N3.frac (825077060919082610606540993515508426814601) (781599608873023787810096728671120200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781599608873023787810096728671120200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781599608873023787810096728671120199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (825077060919082610606540993515508426814601 : Int) * 3 ≤ (4 : Int) * 781599608873023787810096728671120200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 651167252734847319420763934137955519556197 rfl
  have hBridge42 : (q11EdgeS000G019082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781599608873023787810096728671120200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781599608873023787810096728671120199999999 rfl
  have hInt45 : (2 : Int) * 781599608873023787810096728671120200000000 ≤ (825077060919082610606540993515508426814601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 912031965011200256199429523204284880443803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G019082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 825077060919082610606540993515508426814601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G019082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G019082F00LogDown_exact : rdn (q11EdgeS000G019082F00LogArgument / pow2z q11EdgeS000G019082F00LogK) = q11EdgeS000G019082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogArgument = N3.frac (825077060919082610606540993515508426814601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781599608873023787810096728671120200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825077060919082610606540993515508426814601 : Int) * 1 * (781599608873023787810096728671120200000000 : Int) = (825077060919082610606540993515508426814601 : Int) * 97699951109127973476262091083890025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F00LogArgument / pow2z q11EdgeS000G019082F00LogK) = N3.frac (825077060919082610606540993515508426814601) (781599608873023787810096728671120200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781599608873023787810096728671120200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160673331963 : Int) * 781599608873023787810096728671120200000000 ≤ (825077060919082610606540993515508426814601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148336624109377293073495321491959473957376 rfl
  have hInt18 : (825077060919082610606540993515508426814601 : Int) * 1099511627776 < ((1160673331963 : Int)+1) * 781599608873023787810096728671120200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633262984763646494736601407179160726042623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082F00LogArgument / pow2z q11EdgeS000G019082F00LogK)) = N3.frac (1160673331963) 1099511627776 := root129_rdn_cert (1160673331963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F00LogDown = N3.frac (1160673331963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160673331963 : Int) * 1099511627776 = (1160673331963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082F00LogArgument / pow2z q11EdgeS000G019082F00LogK)) = q11EdgeS000G019082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F00LogUp_exact : rup (q11EdgeS000G019082F00LogArgument / pow2z q11EdgeS000G019082F00LogK) = q11EdgeS000G019082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogArgument = N3.frac (825077060919082610606540993515508426814601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781599608873023787810096728671120200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825077060919082610606540993515508426814601 : Int) * 1 * (781599608873023787810096728671120200000000 : Int) = (825077060919082610606540993515508426814601 : Int) * 97699951109127973476262091083890025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F00LogArgument / pow2z q11EdgeS000G019082F00LogK) = N3.frac (825077060919082610606540993515508426814601) (781599608873023787810096728671120200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781599608873023787810096728671120200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160673331964 : Int)-1) * 781599608873023787810096728671120200000000 < (825077060919082610606540993515508426814601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148336624109377293073495321491959473957375 rfl
  have hInt18 : (825077060919082610606540993515508426814601 : Int) * 1099511627776 ≤ (1160673331964 : Int) * 781599608873023787810096728671120200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633262984763646494736601407179160726042624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082F00LogArgument / pow2z q11EdgeS000G019082F00LogK)) = N3.frac (1160673331964) 1099511627776 := root129_rup_cert (1160673331964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F00LogUp = N3.frac (290168332991) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160673331964 : Int) * 274877906944 = (290168332991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082F00LogArgument / pow2z q11EdgeS000G019082F00LogK)) = q11EdgeS000G019082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F00LogY_exact : logCoordinate q11EdgeS000G019082F00LogDown = q11EdgeS000G019082F00LogY := by
  have hBridge1 : q11EdgeS000G019082F00LogDown = N3.frac (1160673331963) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160673331963 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61161704187 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082F00LogDown - (1 : Rat)) = N3.frac (61161704187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160673331963 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260184959739 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082F00LogDown + (1 : Rat)) = N3.frac (2260184959739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61161704187 : Int) * 1099511627776 * (2260184959739 : Int) = (61161704187 : Int) * 1099511627776 * (2260184959739 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082F00LogDown - (1 : Rat)) / (q11EdgeS000G019082F00LogDown + (1 : Rat))) = N3.frac (61161704187) (2260184959739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082F00LogDown = ((q11EdgeS000G019082F00LogDown - (1 : Rat)) / (q11EdgeS000G019082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082F00LogDown = N3.frac (61161704187) (2260184959739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt23 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61161704187 : Int) * 2260184959739 = (61161704187 : Int) * 2260184959739 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082F00LogDown = q11EdgeS000G019082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082F00LogH0 : Rat := ((191385281900675562383101362842660559960215049972003832514080093656451012841881584072253043140752505457836902355439939535647476 : Rat) / 191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055)
def q11EdgeS000G019082F00LogH1 : Rat := ((37471873283299339655585059385851472260971787889230077713959871189495981280035997847753061865057775927 : Rat) / 112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365)
def q11EdgeS000G019082F00LogH2 : Rat := ((1467181345529958395035309994413723965766469336527721506019500269238198011296 : Rat) / 7332069503586132769891962877946712943630007161515113616219277093788852655855)
def q11EdgeS000G019082F00LogH3 : Rat := ((41031556772544439435365463919128008814827757612225 : Rat) / 287057307896998774346899088145986475397691367737051)
def q11EdgeS000G019082F00LogH4 : Rat := ((56226463361065758400408052 : Rat) / 505735169170808120043863979)
def q11EdgeS000G019082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F00LogP1 : Rat := ((3740754059058093330969 : Rat) / 5108436052230385050948121)
def q11EdgeS000G019082F00LogP2 : Rat := ((13993240930359601208249609141445073774478961 : Rat) / 26096118899727161304263553467816952308881033430641)
def q11EdgeS000G019082F00LogP3 : Rat := ((52345272809620528526077367474201861684455480576568127346900243209 : Rat) / 133310354610656959452581143235394780793272857482092974840350492614342775561)
def q11EdgeS000G019082F00LogP4 : Rat := ((195810791735091237591641081618117310137462460491543914738626509020293951035967031639521 : Rat) / 681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881)
def q11EdgeS000G019082F00LogP5 : Rat := ((732480013990421500887833345570945635657172978008353659838415384767373657627933929030920718757746188153625849 : Rat) / 3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601)
def q11EdgeS000G019082F00LogP6 : Rat := ((2740027585513598220447957997806955188942472445032404926578380282304395288549162675771706272399094325777046726054977824463350617681 : Rat) / 17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721)
theorem q11EdgeS000G019082F00LogH6_exact : hsum (q11EdgeS000G019082F00LogY ^ 2) 6 0 = q11EdgeS000G019082F00LogH6 := by
  have hBridge1 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt2 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge6 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge8 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082F00LogH5_exact : hsum (q11EdgeS000G019082F00LogY ^ 2) 5 1 = q11EdgeS000G019082F00LogH5 := by
  have hBridge1 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt2 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge6 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge8 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3740754059058093330969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5108436052230385050948121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH6)) = q11EdgeS000G019082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 5 0 q11EdgeS000G019082F00LogH6 q11EdgeS000G019082F00LogH5 q11EdgeS000G019082F00LogH6_exact hBridge32
theorem q11EdgeS000G019082F00LogH4_exact : hsum (q11EdgeS000G019082F00LogY ^ 2) 4 2 = q11EdgeS000G019082F00LogH4 := by
  have hBridge1 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt2 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge6 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge8 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogH4 = N3.frac (56226463361065758400408052) (505735169170808120043863979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56192796574534235560429331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3740754059058093330969 : Int) * (1 : Int) * (56192796574534235560429331 : Int) = (3740754059058093330969 : Int) * 5108436052230385050948121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH5) = N3.frac (3740754059058093330969) (56192796574534235560429331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56192796574534235560429331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505735169170808120043863979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56192796574534235560429331 + (3740754059058093330969 : Int) * 9) * (505735169170808120043863979 : Int) = (56226463361065758400408052 : Int) * 9 * 56192796574534235560429331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH5)) = N3.frac (56226463361065758400408052) (505735169170808120043863979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505735169170808120043863979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505735169170808120043863979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56226463361065758400408052 : Int) * 505735169170808120043863979 = (56226463361065758400408052 : Int) * 505735169170808120043863979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH5)) = q11EdgeS000G019082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 4 1 q11EdgeS000G019082F00LogH5 q11EdgeS000G019082F00LogH4 q11EdgeS000G019082F00LogH5_exact hBridge32
theorem q11EdgeS000G019082F00LogH3_exact : hsum (q11EdgeS000G019082F00LogY ^ 2) 3 3 = q11EdgeS000G019082F00LogH3 := by
  have hBridge1 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt2 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge6 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge8 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogH3 = N3.frac (41031556772544439435365463919128008814827757612225) (287057307896998774346899088145986475397691367737051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F00LogH4 = N3.frac (56226463361065758400408052) (505735169170808120043863979) := rfl
  have hInt19 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505735169170808120043863979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287057307896998774346899088145986475397691367737051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3740754059058093330969 : Int) * (56226463361065758400408052 : Int) * (287057307896998774346899088145986475397691367737051 : Int) = (23369930116043100094165612558512329443276506932 : Int) * 5108436052230385050948121 * 505735169170808120043863979 := rfl
  have hBridge23 : ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH4) = N3.frac (23369930116043100094165612558512329443276506932) (287057307896998774346899088145986475397691367737051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287057307896998774346899088145986475397691367737051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (287057307896998774346899088145986475397691367737051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287057307896998774346899088145986475397691367737051 + (23369930116043100094165612558512329443276506932 : Int) * 7) * (287057307896998774346899088145986475397691367737051 : Int) = (41031556772544439435365463919128008814827757612225 : Int) * 7 * 287057307896998774346899088145986475397691367737051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH4)) = N3.frac (41031556772544439435365463919128008814827757612225) (287057307896998774346899088145986475397691367737051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (287057307896998774346899088145986475397691367737051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (287057307896998774346899088145986475397691367737051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41031556772544439435365463919128008814827757612225 : Int) * 287057307896998774346899088145986475397691367737051 = (41031556772544439435365463919128008814827757612225 : Int) * 287057307896998774346899088145986475397691367737051 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH4)) = q11EdgeS000G019082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 3 2 q11EdgeS000G019082F00LogH4 q11EdgeS000G019082F00LogH3 q11EdgeS000G019082F00LogH4_exact hBridge32
theorem q11EdgeS000G019082F00LogH2_exact : hsum (q11EdgeS000G019082F00LogY ^ 2) 2 4 = q11EdgeS000G019082F00LogH2 := by
  have hBridge1 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt2 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge6 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge8 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogH2 = N3.frac (1467181345529958395035309994413723965766469336527721506019500269238198011296) (7332069503586132769891962877946712943630007161515113616219277093788852655855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F00LogH3 = N3.frac (41031556772544439435365463919128008814827757612225) (287057307896998774346899088145986475397691367737051) := rfl
  have hInt19 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (287057307896998774346899088145986475397691367737051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1466413900717226553978392575589342588726001432303022723243855418757770531171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3740754059058093330969 : Int) * (41031556772544439435365463919128008814827757612225 : Int) * (1466413900717226553978392575589342588726001432303022723243855418757770531171 : Int) = (153488962546368211383483764876275408093580844939756555128970096085496025 : Int) * 5108436052230385050948121 * 287057307896998774346899088145986475397691367737051 := rfl
  have hBridge23 : ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH3) = N3.frac (153488962546368211383483764876275408093580844939756555128970096085496025) (1466413900717226553978392575589342588726001432303022723243855418757770531171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1466413900717226553978392575589342588726001432303022723243855418757770531171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7332069503586132769891962877946712943630007161515113616219277093788852655855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1466413900717226553978392575589342588726001432303022723243855418757770531171 + (153488962546368211383483764876275408093580844939756555128970096085496025 : Int) * 5) * (7332069503586132769891962877946712943630007161515113616219277093788852655855 : Int) = (1467181345529958395035309994413723965766469336527721506019500269238198011296 : Int) * 5 * 1466413900717226553978392575589342588726001432303022723243855418757770531171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH3)) = N3.frac (1467181345529958395035309994413723965766469336527721506019500269238198011296) (7332069503586132769891962877946712943630007161515113616219277093788852655855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7332069503586132769891962877946712943630007161515113616219277093788852655855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7332069503586132769891962877946712943630007161515113616219277093788852655855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1467181345529958395035309994413723965766469336527721506019500269238198011296 : Int) * 7332069503586132769891962877946712943630007161515113616219277093788852655855 = (1467181345529958395035309994413723965766469336527721506019500269238198011296 : Int) * 7332069503586132769891962877946712943630007161515113616219277093788852655855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH3)) = q11EdgeS000G019082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 2 3 q11EdgeS000G019082F00LogH3 q11EdgeS000G019082F00LogH2 q11EdgeS000G019082F00LogH3_exact hBridge32
theorem q11EdgeS000G019082F00LogH1_exact : hsum (q11EdgeS000G019082F00LogY ^ 2) 1 5 = q11EdgeS000G019082F00LogH1 := by
  have hBridge1 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt2 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge6 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge8 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogH1 = N3.frac (37471873283299339655585059385851472260971787889230077713959871189495981280035997847753061865057775927) (112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F00LogH2 = N3.frac (1467181345529958395035309994413723965766469336527721506019500269238198011296) (7332069503586132769891962877946712943630007161515113616219277093788852655855) := rfl
  have hInt19 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7332069503586132769891962877946712943630007161515113616219277093788852655855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37455408189578343135113578758056450286291207427557555144204090589499990184025467610461967736671898455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3740754059058093330969 : Int) * (1467181345529958395035309994413723965766469336527721506019500269238198011296 : Int) * (37455408189578343135113578758056450286291207427557555144204090589499990184025467610461967736671898455 : Int) = (5488364573665506823826875931673991560193487224174189918593533331997032003510079097031376128625824 : Int) * 5108436052230385050948121 * 7332069503586132769891962877946712943630007161515113616219277093788852655855 := rfl
  have hBridge23 : ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH2) = N3.frac (5488364573665506823826875931673991560193487224174189918593533331997032003510079097031376128625824) (37455408189578343135113578758056450286291207427557555144204090589499990184025467610461967736671898455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37455408189578343135113578758056450286291207427557555144204090589499990184025467610461967736671898455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37455408189578343135113578758056450286291207427557555144204090589499990184025467610461967736671898455 + (5488364573665506823826875931673991560193487224174189918593533331997032003510079097031376128625824 : Int) * 3) * (112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365 : Int) = (37471873283299339655585059385851472260971787889230077713959871189495981280035997847753061865057775927 : Int) * 3 * 37455408189578343135113578758056450286291207427557555144204090589499990184025467610461967736671898455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH2)) = N3.frac (37471873283299339655585059385851472260971787889230077713959871189495981280035997847753061865057775927) (112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37471873283299339655585059385851472260971787889230077713959871189495981280035997847753061865057775927 : Int) * 112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365 = (37471873283299339655585059385851472260971787889230077713959871189495981280035997847753061865057775927 : Int) * 112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH2)) = q11EdgeS000G019082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 1 4 q11EdgeS000G019082F00LogH2 q11EdgeS000G019082F00LogH1 q11EdgeS000G019082F00LogH2_exact hBridge32
theorem q11EdgeS000G019082F00LogH0_exact : hsum (q11EdgeS000G019082F00LogY ^ 2) 0 6 = q11EdgeS000G019082F00LogH0 := by
  have hBridge1 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt2 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge6 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge8 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F00LogH0 = N3.frac (191385281900675562383101362842660559960215049972003832514080093656451012841881584072253043140752505457836902355439939535647476) (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F00LogH1 = N3.frac (37471873283299339655585059385851472260971787889230077713959871189495981280035997847753061865057775927) (112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365) := rfl
  have hInt19 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3740754059058093330969 : Int) * (37471873283299339655585059385851472260971787889230077713959871189495981280035997847753061865057775927 : Int) * (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 : Int) = (46724354028337509221774870052096997118529970761685670802933845976816970615359557457298029898865558621449223828744750594421 : Int) * 5108436052230385050948121 * 112366224568735029405340736274169350858873622282672665432612271768499970552076402831385903210015695365 := rfl
  have hBridge23 : ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH1) = N3.frac (46724354028337509221774870052096997118529970761685670802933845976816970615359557457298029898865558621449223828744750594421) (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 + (46724354028337509221774870052096997118529970761685670802933845976816970615359557457298029898865558621449223828744750594421 : Int) * 1) * (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 : Int) = (191385281900675562383101362842660559960215049972003832514080093656451012841881584072253043140752505457836902355439939535647476 : Int) * 1 * 191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH1)) = N3.frac (191385281900675562383101362842660559960215049972003832514080093656451012841881584072253043140752505457836902355439939535647476) (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191385281900675562383101362842660559960215049972003832514080093656451012841881584072253043140752505457836902355439939535647476 : Int) * 191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 = (191385281900675562383101362842660559960215049972003832514080093656451012841881584072253043140752505457836902355439939535647476 : Int) * 191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F00LogY ^ 2) * q11EdgeS000G019082F00LogH1)) = q11EdgeS000G019082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 0 5 q11EdgeS000G019082F00LogH1 q11EdgeS000G019082F00LogH0 q11EdgeS000G019082F00LogH1_exact hBridge32
theorem q11EdgeS000G019082F00LogP0_exact : (q11EdgeS000G019082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F00LogP0 := by
  have hBridge1 : q11EdgeS000G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082F00LogP1_exact : (q11EdgeS000G019082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F00LogP1 := by
  have hBridge1 : q11EdgeS000G019082F00LogP1 = N3.frac (3740754059058093330969) (5108436052230385050948121) := rfl
  have hBridge2 : q11EdgeS000G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt4 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge8 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge10 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3740754059058093330969 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 1 * 5108436052230385050948121 := rfl
  have hBridge15 : (q11EdgeS000G019082F00LogP0 * (q11EdgeS000G019082F00LogY ^ 2)) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3740754059058093330969 : Int) * 5108436052230385050948121 = (3740754059058093330969 : Int) * 5108436052230385050948121 := rfl
  have hBridge19 : (q11EdgeS000G019082F00LogP0 * (q11EdgeS000G019082F00LogY ^ 2)) = q11EdgeS000G019082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 0 q11EdgeS000G019082F00LogP0 q11EdgeS000G019082F00LogP1 q11EdgeS000G019082F00LogP0_exact hBridge19
theorem q11EdgeS000G019082F00LogP2_exact : (q11EdgeS000G019082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F00LogP2 := by
  have hBridge1 : q11EdgeS000G019082F00LogP2 = N3.frac (13993240930359601208249609141445073774478961) (26096118899727161304263553467816952308881033430641) := rfl
  have hBridge2 : q11EdgeS000G019082F00LogP1 = N3.frac (3740754059058093330969) (5108436052230385050948121) := rfl
  have hBridge3 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt4 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge8 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge10 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge9.trans hBridge8
  have hInt11 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26096118899727161304263553467816952308881033430641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3740754059058093330969 : Int) * (3740754059058093330969 : Int) * (26096118899727161304263553467816952308881033430641 : Int) = (13993240930359601208249609141445073774478961 : Int) * 5108436052230385050948121 * 5108436052230385050948121 := rfl
  have hBridge15 : (q11EdgeS000G019082F00LogP1 * (q11EdgeS000G019082F00LogY ^ 2)) = N3.frac (13993240930359601208249609141445073774478961) (26096118899727161304263553467816952308881033430641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26096118899727161304263553467816952308881033430641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26096118899727161304263553467816952308881033430641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13993240930359601208249609141445073774478961 : Int) * 26096118899727161304263553467816952308881033430641 = (13993240930359601208249609141445073774478961 : Int) * 26096118899727161304263553467816952308881033430641 := rfl
  have hBridge19 : (q11EdgeS000G019082F00LogP1 * (q11EdgeS000G019082F00LogY ^ 2)) = q11EdgeS000G019082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 1 q11EdgeS000G019082F00LogP1 q11EdgeS000G019082F00LogP2 q11EdgeS000G019082F00LogP1_exact hBridge19
theorem q11EdgeS000G019082F00LogP3_exact : (q11EdgeS000G019082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F00LogP3 := by
  have hBridge1 : q11EdgeS000G019082F00LogP3 = N3.frac (52345272809620528526077367474201861684455480576568127346900243209) (133310354610656959452581143235394780793272857482092974840350492614342775561) := rfl
  have hBridge2 : q11EdgeS000G019082F00LogP2 = N3.frac (13993240930359601208249609141445073774478961) (26096118899727161304263553467816952308881033430641) := rfl
  have hBridge3 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt4 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge8 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge10 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge9.trans hBridge8
  have hInt11 : (26096118899727161304263553467816952308881033430641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133310354610656959452581143235394780793272857482092974840350492614342775561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13993240930359601208249609141445073774478961 : Int) * (3740754059058093330969 : Int) * (133310354610656959452581143235394780793272857482092974840350492614342775561 : Int) = (52345272809620528526077367474201861684455480576568127346900243209 : Int) * 26096118899727161304263553467816952308881033430641 * 5108436052230385050948121 := rfl
  have hBridge15 : (q11EdgeS000G019082F00LogP2 * (q11EdgeS000G019082F00LogY ^ 2)) = N3.frac (52345272809620528526077367474201861684455480576568127346900243209) (133310354610656959452581143235394780793272857482092974840350492614342775561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133310354610656959452581143235394780793272857482092974840350492614342775561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133310354610656959452581143235394780793272857482092974840350492614342775561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52345272809620528526077367474201861684455480576568127346900243209 : Int) * 133310354610656959452581143235394780793272857482092974840350492614342775561 = (52345272809620528526077367474201861684455480576568127346900243209 : Int) * 133310354610656959452581143235394780793272857482092974840350492614342775561 := rfl
  have hBridge19 : (q11EdgeS000G019082F00LogP2 * (q11EdgeS000G019082F00LogY ^ 2)) = q11EdgeS000G019082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 2 q11EdgeS000G019082F00LogP2 q11EdgeS000G019082F00LogP3 q11EdgeS000G019082F00LogP2_exact hBridge19
theorem q11EdgeS000G019082F00LogP4_exact : (q11EdgeS000G019082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F00LogP4 := by
  have hBridge1 : q11EdgeS000G019082F00LogP4 = N3.frac (195810791735091237591641081618117310137462460491543914738626509020293951035967031639521) (681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881) := rfl
  have hBridge2 : q11EdgeS000G019082F00LogP3 = N3.frac (52345272809620528526077367474201861684455480576568127346900243209) (133310354610656959452581143235394780793272857482092974840350492614342775561) := rfl
  have hBridge3 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt4 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge8 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge10 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge9.trans hBridge8
  have hInt11 : (133310354610656959452581143235394780793272857482092974840350492614342775561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52345272809620528526077367474201861684455480576568127346900243209 : Int) * (3740754059058093330969 : Int) * (681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881 : Int) = (195810791735091237591641081618117310137462460491543914738626509020293951035967031639521 : Int) * 133310354610656959452581143235394780793272857482092974840350492614342775561 * 5108436052230385050948121 := rfl
  have hBridge15 : (q11EdgeS000G019082F00LogP3 * (q11EdgeS000G019082F00LogY ^ 2)) = N3.frac (195810791735091237591641081618117310137462460491543914738626509020293951035967031639521) (681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195810791735091237591641081618117310137462460491543914738626509020293951035967031639521 : Int) * 681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881 = (195810791735091237591641081618117310137462460491543914738626509020293951035967031639521 : Int) * 681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881 := rfl
  have hBridge19 : (q11EdgeS000G019082F00LogP3 * (q11EdgeS000G019082F00LogY ^ 2)) = q11EdgeS000G019082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 3 q11EdgeS000G019082F00LogP3 q11EdgeS000G019082F00LogP4 q11EdgeS000G019082F00LogP3_exact hBridge19
theorem q11EdgeS000G019082F00LogP5_exact : (q11EdgeS000G019082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F00LogP5 := by
  have hBridge1 : q11EdgeS000G019082F00LogP5 = N3.frac (732480013990421500887833345570945635657172978008353659838415384767373657627933929030920718757746188153625849) (3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601) := rfl
  have hBridge2 : q11EdgeS000G019082F00LogP4 = N3.frac (195810791735091237591641081618117310137462460491543914738626509020293951035967031639521) (681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881) := rfl
  have hBridge3 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt4 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge8 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge10 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge9.trans hBridge8
  have hInt11 : (681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195810791735091237591641081618117310137462460491543914738626509020293951035967031639521 : Int) * (3740754059058093330969 : Int) * (3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601 : Int) = (732480013990421500887833345570945635657172978008353659838415384767373657627933929030920718757746188153625849 : Int) * 681007421628697147911155977419208187023476498682864638985528919809090730618644865644763049757670881 * 5108436052230385050948121 := rfl
  have hBridge15 : (q11EdgeS000G019082F00LogP4 * (q11EdgeS000G019082F00LogY ^ 2)) = N3.frac (732480013990421500887833345570945635657172978008353659838415384767373657627933929030920718757746188153625849) (3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (732480013990421500887833345570945635657172978008353659838415384767373657627933929030920718757746188153625849 : Int) * 3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601 = (732480013990421500887833345570945635657172978008353659838415384767373657627933929030920718757746188153625849 : Int) * 3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601 := rfl
  have hBridge19 : (q11EdgeS000G019082F00LogP4 * (q11EdgeS000G019082F00LogY ^ 2)) = q11EdgeS000G019082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 4 q11EdgeS000G019082F00LogP4 q11EdgeS000G019082F00LogP5 q11EdgeS000G019082F00LogP4_exact hBridge19
theorem q11EdgeS000G019082F00LogP6_exact : (q11EdgeS000G019082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F00LogP6 := by
  have hBridge1 : q11EdgeS000G019082F00LogP6 = N3.frac (2740027585513598220447957997806955188942472445032404926578380282304395288549162675771706272399094325777046726054977824463350617681) (17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721) := rfl
  have hBridge2 : q11EdgeS000G019082F00LogP5 = N3.frac (732480013990421500887833345570945635657172978008353659838415384767373657627933929030920718757746188153625849) (3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601) := rfl
  have hBridge3 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hInt4 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge8 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge10 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge9.trans hBridge8
  have hInt11 : (3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (732480013990421500887833345570945635657172978008353659838415384767373657627933929030920718757746188153625849 : Int) * (3740754059058093330969 : Int) * (17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721 : Int) = (2740027585513598220447957997806955188942472445032404926578380282304395288549162675771706272399094325777046726054977824463350617681 : Int) * 3478882864484494997706901599501972053874482181840766306241402905644985379477567718450831729288247998167553693302021723364601 * 5108436052230385050948121 := rfl
  have hBridge15 : (q11EdgeS000G019082F00LogP5 * (q11EdgeS000G019082F00LogY ^ 2)) = N3.frac (2740027585513598220447957997806955188942472445032404926578380282304395288549162675771706272399094325777046726054977824463350617681) (17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2740027585513598220447957997806955188942472445032404926578380282304395288549162675771706272399094325777046726054977824463350617681 : Int) * 17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721 = (2740027585513598220447957997806955188942472445032404926578380282304395288549162675771706272399094325777046726054977824463350617681 : Int) * 17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721 := rfl
  have hBridge19 : (q11EdgeS000G019082F00LogP5 * (q11EdgeS000G019082F00LogY ^ 2)) = q11EdgeS000G019082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00LogY ^ 2) 5 q11EdgeS000G019082F00LogP5 q11EdgeS000G019082F00LogP6 q11EdgeS000G019082F00LogP5_exact hBridge19
def q11EdgeS000G019082F00LogPositive : QI := ⟨((2345891324443 : Rat) / 1099511627776), ((2345891324445 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F00LogPositive_exact : logPos q11EdgeS000G019082F00LogArgument q11EdgeS000G019082F00LogK = q11EdgeS000G019082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082F00LogArgument q11EdgeS000G019082F00LogK q11EdgeS000G019082F00LogDown q11EdgeS000G019082F00LogUp q11EdgeS000G019082F00LogY q11EdgeS000G019082F00LogH0 q11EdgeS000G019082F00LogP6 q11EdgeS000G019082F00LogPositive
    q11EdgeS000G019082F00LogDown_exact q11EdgeS000G019082F00LogUp_exact q11EdgeS000G019082F00LogY_exact q11EdgeS000G019082F00LogH0_exact q11EdgeS000G019082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F00LogDown = N3.frac (1160673331963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082F00LogUp = N3.frac (290168332991) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G019082F00LogY = N3.frac (61161704187) (2260184959739) := rfl
  have hBridge7 : q11EdgeS000G019082F00LogH0 = N3.frac (191385281900675562383101362842660559960215049972003832514080093656451012841881584072253043140752505457836902355439939535647476) (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055) := rfl
  have hBridge8 : q11EdgeS000G019082F00LogP6 = N3.frac (2740027585513598220447957997806955188942472445032404926578380282304395288549162675771706272399094325777046726054977824463350617681) (17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160673331963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160673331962 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260184959739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260184959738 rfl
  have hInt15 : (0 : Int) * 2260184959739 ≤ (61161704187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61161704187 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G019082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61161704187 : Int) * (191385281900675562383101362842660559960215049972003832514080093656451012841881584072253043140752505457836902355439939535647476 : Int) * (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 : Int) = (11705449997354723861935110321819358592338449375293121035856459200641112051691699649510111459185254143391323622755821112124437068625182012 : Int) * 2260184959739 * 191338557546647224873879587972608462963096520001242146843277159810474195871266224514795745110853639899215453131611194785053055 := rfl
  have hBridge21 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0) = N3.frac (11705449997354723861935110321819358592338449375293121035856459200641112051691699649510111459185254143391323622755821112124437068625182012) (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11705449997354723861935110321819358592338449375293121035856459200641112051691699649510111459185254143391323622755821112124437068625182012 : Int) * (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 : Int) = (23410899994709447723870220643638717184676898750586242071712918401282224103383399299020222918370508286782647245511642224248874137250364024 : Int) * 1 * 432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) = N3.frac (23410899994709447723870220643638717184676898750586242071712918401282224103383399299020222918370508286782647245511642224248874137250364024) (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40167217500772343238205730911529615019004273171724530071026031579578833443023996076861746154585619965221093218991858606826393799543964449276622706044448672467819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61161704187 : Int) * (2740027585513598220447957997806955188942472445032404926578380282304395288549162675771706272399094325777046726054977824463350617681 : Int) * (40167217500772343238205730911529615019004273171724530071026031579578833443023996076861746154585619965221093218991858606826393799543964449276622706044448672467819 : Int) = (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347 : Int) * 2260184959739 * 17771650646419107247276398964741697577176098118698874838989477176485187737063178261408851990950922147034941732984533442402588604080897907993218864721 := rfl
  have hBridge31 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) = N3.frac (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347) (40167217500772343238205730911529615019004273171724530071026031579578833443023996076861746154585619965221093218991858606826393799543964449276622706044448672467819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260184959739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61161704187 : Int) * (61161704187 : Int) * (5108436052230385050948121 : Int) = (3740754059058093330969 : Int) * 2260184959739 * 2260184959739 := rfl
  have hBridge36 : (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) = N3.frac (3740754059058093330969) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G019082F00LogY ^ 2) = (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogY) := pow_two q11EdgeS000G019082F00LogY
  have hBridge38 : (q11EdgeS000G019082F00LogY ^ 2) = N3.frac (3740754059058093330969) (5108436052230385050948121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5108436052230385050948121 - (3740754059058093330969 : Int) * 1) * (5108436052230385050948121 : Int) = (5104695298171326957617152 : Int) * 1 * 5108436052230385050948121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2)) = N3.frac (5104695298171326957617152) (5108436052230385050948121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40167217500772343238205730911529615019004273171724530071026031579578833443023996076861746154585619965221093218991858606826393799543964449276622706044448672467819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5108436052230385050948121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40137804255628268161882828130584404206127280482880540078220588861159844097492171038241921265304763384424911756389958449792304621309565623433985670328651117232128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5104695298171326957617152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347 : Int) * 5108436052230385050948121 * (40137804255628268161882828130584404206127280482880540078220588861159844097492171038241921265304763384424911756389958449792304621309565623433985670328651117232128 : Int) = (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347 : Int) * 40167217500772343238205730911529615019004273171724530071026031579578833443023996076861746154585619965221093218991858606826393799543964449276622706044448672467819 * (5104695298171326957617152 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))) = N3.frac (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347) (40137804255628268161882828130584404206127280482880540078220588861159844097492171038241921265304763384424911756389958449792304621309565623433985670328651117232128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40137804255628268161882828130584404206127280482880540078220588861159844097492171038241921265304763384424911756389958449792304621309565623433985670328651117232128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347 : Int) * (20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064 : Int) = (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347 : Int) * 1 * 40137804255628268161882828130584404206127280482880540078220588861159844097492171038241921265304763384424911756389958449792304621309565623433985670328651117232128 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2)))) = N3.frac (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347) (20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G019082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G019082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G019082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G019082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((290168332991 : Int) * 1099511627776 - (1160673331963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G019082F00LogUp - q11EdgeS000G019082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160673331963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160673331963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160673331963 : Int) = (1 : Int) * 1099511627776 * (1160673331963 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G019082F00LogUp - q11EdgeS000G019082F00LogDown) / q11EdgeS000G019082F00LogDown) = N3.frac (1) (1160673331963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((23410899994709447723870220643638717184676898750586242071712918401282224103383399299020222918370508286782647245511642224248874137250364024 : Int) * 20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064 - (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347 : Int) * 432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645) * (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) = (59752755564476230462477881990793499990048140774364604823178206186017517326750772642714719514144233716817234066276019186988230894175680204418978331882467846900739 : Int) * 432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 * 20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) = N3.frac (59752755564476230462477881990793499990048140774364604823178206186017517326750772642714719514144233716817234066276019186988230894175680204418978331882467846900739) (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G019082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((59752755564476230462477881990793499990048140774364604823178206186017517326750772642714719514144233716817234066276019186988230894175680204418978331882467846900739 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520) * (105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 : Int) = (224592088555438249184290998894201419786720220092808993639559265368031407524735616809323337838296121394268576945652762905367282854096913035958698829840582080270753750583715335827 : Int) * 1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) + ((q11EdgeS000G019082F00LogK : Rat) * L2.lo)) = N3.frac (224592088555438249184290998894201419786720220092808993639559265368031407524735616809323337838296121394268576945652762905367282854096913035958698829840582080270753750583715335827) (105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((23410899994709447723870220643638717184676898750586242071712918401282224103383399299020222918370508286782647245511642224248874137250364024 : Int) * 20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064 + (167584756649402540825007621690069787997264193043470567748588348895894975328160395982090490976725849959885940773451379198672262501469053930347 : Int) * 432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645) * (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) = (59752755564476230480912205222227779480798979160272281502877267420799279779095491021263166800241877274847188073715862682575684379255331916272927207044063779238909 : Int) * 432460529985087192566005615894603967497056980701778489892962313389054889265796251681924155973183240187529882953957289753456825874153952645 * 20068902127814134080941414065292202103063640241440270039110294430579922048746085519120960632652381692212455878194979224896152310654782811716992835164325558616064 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) = N3.frac (59752755564476230480912205222227779480798979160272281502877267420799279779095491021263166800241877274847188073715862682575684379255331916272927207044063779238909) (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160673331963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((59752755564476230480912205222227779480798979160272281502877267420799279779095491021263166800241877274847188073715862682575684379255331916272927207044063779238909 : Int) * 1160673331963 + (1 : Int) * 1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520) * (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) = (59752755565427221243457754974434857082908246013787395337558939993280068093497535782220860932656980887906887309361688604782381049090541116952585620243120520573949 : Int) * 1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 * 1160673331963 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) + ((q11EdgeS000G019082F00LogUp - q11EdgeS000G019082F00LogDown) / q11EdgeS000G019082F00LogDown)) = N3.frac (59752755565427221243457754974434857082908246013787395337558939993280068093497535782220860932656980887906887309361688604782381049090541116952585620243120520573949) (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G019082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((59752755565427221243457754974434857082908246013787395337558939993280068093497535782220860932656980887906887309361688604782381049090541116952585620243120520573949 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520) * (105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 : Int) = (224592088555528942732902758254965988994504437789971240711911315619715614994980974486835681107315806308070209993469355350455593608378627712304664446030413989222180620720177901933 : Int) * 1103789617029777374451777773591071115668500213279214852151066193681895712681034703551652834795880993071685073300723857369288377086013054644434605934037905723883520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) + ((q11EdgeS000G019082F00LogUp - q11EdgeS000G019082F00LogDown) / q11EdgeS000G019082F00LogDown)) + ((q11EdgeS000G019082F00LogK : Rat) * L2.hi)) = N3.frac (224592088555528942732902758254965988994504437789971240711911315619715614994980974486835681107315806308070209993469355350455593608378627712304664446030413989222180620720177901933) (105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345891324443 : Int) * 105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 ≤ (224592088555438249184290998894201419786720220092808993639559265368031407524735616809323337838296121394268576945652762905367282854096913035958698829840582080270753750583715335827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84365968570566423835502987812375490750851140442437362591885412974264289225505518871913346146147373237263281287554996714227237222659118880331652305597114374757959052959261130752 rfl
  have hInt114 : (224592088555438249184290998894201419786720220092808993639559265368031407524735616809323337838296121394268576945652762905367282854096913035958698829840582080270753750583715335827 : Int) * 1099511627776 < ((2345891324443 : Int)+1) * 105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20899612277152518277589222346074742295537505996086392686803608487403316430263324163942217474980803744823384180729978086768434725393578744297807641420355577242040947040738869247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) + ((q11EdgeS000G019082F00LogK : Rat) * L2.lo))) = N3.frac (2345891324443) 1099511627776 := root129_rdn_cert (2345891324443 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345891324445 : Int)-1) * 105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 < (224592088555528942732902758254965988994504437789971240711911315619715614994980974486835681107315806308070209993469355350455593608378627712304664446030413989222180620720177901933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78818998985744801531867495212157228074070988499606824473449832634568989678672093887968613885682997027034217819902475423646030736148079643111133589588427724324878362657326891007 rfl
  have hInt118 : (224592088555528942732902758254965988994504437789971240711911315619715614994980974486835681107315806308070209993469355350455593608378627712304664446030413989222180620720177901933 : Int) * 1099511627776 ≤ (2345891324445 : Int) * 105265580847718942113092210158450233046388646438523755278689021461667605655768843035855563621128176982086665468284974800995671948052697624629459947017469952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26446581861974140581224714946293004972317657938916930805239188827098615977096749147886949735445179955052447648382499377349641211904617981518326357429042227675121637342673108992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) + ((q11EdgeS000G019082F00LogUp - q11EdgeS000G019082F00LogDown) / q11EdgeS000G019082F00LogDown)) + ((q11EdgeS000G019082F00LogK : Rat) * L2.hi))) = N3.frac (2345891324445) 1099511627776 := root129_rup_cert (2345891324445 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G019082F00LogPositive.lo = N3.frac (2345891324443) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G019082F00LogPositive.hi = N3.frac (2345891324445) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345891324443 : Int) * 1099511627776 = (2345891324443 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) + ((q11EdgeS000G019082F00LogK : Rat) * L2.lo))) = q11EdgeS000G019082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345891324445 : Int) * 1099511627776 = (2345891324445 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F00LogY * q11EdgeS000G019082F00LogP6) / ((1 : Rat) - (q11EdgeS000G019082F00LogY ^ 2))))) + ((q11EdgeS000G019082F00LogUp - q11EdgeS000G019082F00LogDown) / q11EdgeS000G019082F00LogDown)) + ((q11EdgeS000G019082F00LogK : Rat) * L2.hi))) = q11EdgeS000G019082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G019082F00LogValue : QI := ⟨((2345891324443 : Rat) / 1099511627776), ((2345891324445 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F00LogValue_exact : logI q11EdgeS000G019082F00LogArgument = q11EdgeS000G019082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082F00LogArgument q11EdgeS000G019082F00LogK q11EdgeS000G019082F00LogPositive q11EdgeS000G019082F00LogValue q11EdgeS000G019082F00LogK_exact q11EdgeS000G019082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F00LogArgument = N3.frac (825077060919082610606540993515508426814601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (825077060919082610606540993515508426814601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825077060919082610606540993515508426814600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F00LogPositive.lo = N3.frac (2345891324443) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082F00LogPositive.hi = N3.frac (2345891324445) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082F00LogValue.lo = N3.frac (2345891324443) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082F00LogValue.hi = N3.frac (2345891324445) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345891324443 : Int) * 1099511627776 = (2345891324443 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082F00LogPositive.lo = q11EdgeS000G019082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345891324445 : Int) * 1099511627776 = (2345891324445 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082F00LogPositive.hi = q11EdgeS000G019082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082F00AtanMagnitude : Rat := ((908274455901062762301 : Rat) / 10703909412500000000)
def q11EdgeS000G019082F00AtanReduced : Rat := ((10703909412500000000 : Rat) / 908274455901062762301)
def q11EdgeS000G019082F00AtanRatio : Rat := ((10703909412500000000 : Rat) / 908274455901062762301)
def q11EdgeS000G019082F00AtanDown : Rat := ((3239404341 : Rat) / 274877906944)
def q11EdgeS000G019082F00AtanUp : Rat := ((12957617365 : Rat) / 1099511627776)
def q11EdgeS000G019082F00AtanIndex : Nat := 0
theorem q11EdgeS000G019082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082F00AtanArgument = q11EdgeS000G019082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082F00AtanArgument = N3.frac (908274455901062762301) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (908274455901062762301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908274455901062762301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082F00AtanMagnitude = N3.frac (908274455901062762301) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908274455901062762301 : Int) * 10703909412500000000 = (908274455901062762301 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082F00AtanArgument = q11EdgeS000G019082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082F00AtanMagnitude = q11EdgeS000G019082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G019082F00AtanMagnitude = N3.frac (908274455901062762301) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (908274455901062762301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897570546488562762300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (908274455901062762301 : Int) = (10703909412500000000 : Int) * 1 * (908274455901062762301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082F00AtanMagnitude) = N3.frac (10703909412500000000) (908274455901062762301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082F00AtanReduced = N3.frac (10703909412500000000) (908274455901062762301) := rfl
  have hInt14 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 908274455901062762301 = (10703909412500000000 : Int) * 908274455901062762301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082F00AtanMagnitude) = q11EdgeS000G019082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082F00AtanIndex_exact : atIdx q11EdgeS000G019082F00AtanReduced = q11EdgeS000G019082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G019082F00AtanReduced = N3.frac (10703909412500000000) (908274455901062762301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908274455901062762301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908274455901062762300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 908274455901062762301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822643180601062762300 rfl
  have hBridge13 : q11EdgeS000G019082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082F00AtanIndex]
theorem q11EdgeS000G019082F00AtanRatio_exact : (q11EdgeS000G019082F00AtanReduced - (q11EdgeS000G019082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082F00AtanReduced * ((q11EdgeS000G019082F00AtanIndex : Rat) / 4)) = q11EdgeS000G019082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G019082F00AtanReduced = N3.frac (10703909412500000000) (908274455901062762301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 908274455901062762301) * (908274455901062762301 : Int) = (10703909412500000000 : Int) * 908274455901062762301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082F00AtanReduced - ((q11EdgeS000G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (908274455901062762301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908274455901062762301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082F00AtanReduced * ((q11EdgeS000G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082F00AtanReduced * ((q11EdgeS000G019082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (908274455901062762301 : Int) = (10703909412500000000 : Int) * 908274455901062762301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F00AtanReduced - ((q11EdgeS000G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F00AtanReduced * ((q11EdgeS000G019082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (908274455901062762301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082F00AtanRatio = N3.frac (10703909412500000000) (908274455901062762301) := rfl
  have hInt35 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908274455901062762301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 908274455901062762301 = (10703909412500000000 : Int) * 908274455901062762301 := rfl
  have hBridge38 : ((q11EdgeS000G019082F00AtanReduced - ((q11EdgeS000G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F00AtanReduced * ((q11EdgeS000G019082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082F00AtanDown_exact : rdn q11EdgeS000G019082F00AtanRatio = q11EdgeS000G019082F00AtanDown := by
  have hBridge1 : q11EdgeS000G019082F00AtanRatio = N3.frac (10703909412500000000) (908274455901062762301) := rfl
  have hInt2 : 0 < (908274455901062762301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12957617364 : Int) * 908274455901062762301 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643459726754757805436 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((12957617364 : Int)+1) * 908274455901062762301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264814729146304956864 rfl
  have hBridge5 : (rdn q11EdgeS000G019082F00AtanRatio) = N3.frac (12957617364) 1099511627776 := root129_rdn_cert (12957617364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12957617364 : Int) * 274877906944 = (3239404341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082F00AtanRatio) = q11EdgeS000G019082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082F00AtanUp_exact : rup q11EdgeS000G019082F00AtanRatio = q11EdgeS000G019082F00AtanUp := by
  have hBridge1 : q11EdgeS000G019082F00AtanRatio = N3.frac (10703909412500000000) (908274455901062762301) := rfl
  have hInt2 : 0 < (908274455901062762301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12957617365 : Int)-1) * 908274455901062762301 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643459726754757805435 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (12957617365 : Int) * 908274455901062762301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264814729146304956865 rfl
  have hBridge5 : (rup q11EdgeS000G019082F00AtanRatio) = N3.frac (12957617365) 1099511627776 := root129_rup_cert (12957617365 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F00AtanUp = N3.frac (12957617365) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12957617365 : Int) * 1099511627776 = (12957617365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082F00AtanRatio) = q11EdgeS000G019082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082F00AtanH0 : Rat := ((948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G019082F00AtanH1 : Rat := ((12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G019082F00AtanH2 : Rat := ((33211359673097417959191230467187158550372321991806243928956262055038437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G019082F00AtanH3 : Rat := ((62792115681532397172923192009571474810281365335 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G019082F00AtanH4 : Rat := ((831042057320697150811967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G019082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F00AtanP1 : Rat := ((10493740484489644281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G019082F00AtanP2 : Rat := ((110118589355816954284817295529916006961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G019082F00AtanP3 : Rat := ((1155555899218026791582027766394071069252381746342809840041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G019082F00AtanP4 : Rat := ((12126103721715043022848874369624477115184946836387146228477355423490600455521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G019082F00AtanP5 : Rat := ((127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G019082F00AtanP6 : Rat := ((1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G019082F00AtanH6_exact : hsum (-q11EdgeS000G019082F00AtanDown ^ 2) 6 0 = q11EdgeS000G019082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge8 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (-10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082F00AtanH5_exact : hsum (-q11EdgeS000G019082F00AtanDown ^ 2) 5 1 = q11EdgeS000G019082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge8 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (-10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10493740484489644281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH6)) = q11EdgeS000G019082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F00AtanDown ^ 2) 5 0 q11EdgeS000G019082F00AtanH6 q11EdgeS000G019082F00AtanH5 q11EdgeS000G019082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_982a51b082b0b7c6 : q11EdgeS000G019082F00AtanH4 = N3.frac (831042057320697150811967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanH4_exact : hsum (-q11EdgeS000G019082F00AtanDown ^ 2) 4 2 = q11EdgeS000G019082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge8 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (-10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F00AtanH4 = N3.frac (831042057320697150811967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_982a51b082b0b7c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10493740484489644281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-10493740484489644281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH5) = N3.frac (-10493740484489644281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-10493740484489644281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831042057320697150811967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH5)) = N3.frac (831042057320697150811967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831042057320697150811967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831042057320697150811967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH5)) = q11EdgeS000G019082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F00AtanDown ^ 2) 4 1 q11EdgeS000G019082F00AtanH5 q11EdgeS000G019082F00AtanH4 q11EdgeS000G019082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_014b36656eae54c4 : q11EdgeS000G019082F00AtanH3 = N3.frac (62792115681532397172923192009571474810281365335) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanH3_exact : hsum (-q11EdgeS000G019082F00AtanDown ^ 2) 3 3 = q11EdgeS000G019082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge8 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (-10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F00AtanH3 = N3.frac (62792115681532397172923192009571474810281365335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_014b36656eae54c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F00AtanH4 = N3.frac (831042057320697150811967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_982a51b082b0b7c6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10493740484489644281 : Int) * (831042057320697150811967 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-968971075691084805912949458044455794212303 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH4) = N3.frac (-968971075691084805912949458044455794212303) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-968971075691084805912949458044455794212303 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62792115681532397172923192009571474810281365335 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH4)) = N3.frac (62792115681532397172923192009571474810281365335) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62792115681532397172923192009571474810281365335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62792115681532397172923192009571474810281365335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH4)) = q11EdgeS000G019082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F00AtanDown ^ 2) 3 2 q11EdgeS000G019082F00AtanH4 q11EdgeS000G019082F00AtanH3 q11EdgeS000G019082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b17ac6c46a94d6c : q11EdgeS000G019082F00AtanH2 = N3.frac (33211359673097417959191230467187158550372321991806243928956262055038437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanH2_exact : hsum (-q11EdgeS000G019082F00AtanDown ^ 2) 2 4 = q11EdgeS000G019082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge8 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (-10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F00AtanH2 = N3.frac (33211359673097417959191230467187158550372321991806243928956262055038437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b17ac6c46a94d6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F00AtanH3 = N3.frac (62792115681532397172923192009571474810281365335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_014b36656eae54c4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10493740484489644281 : Int) * (62792115681532397172923192009571474810281365335 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-658924166434053567706424004205287909727987352748273552677154399135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH3) = N3.frac (-658924166434053567706424004205287909727987352748273552677154399135) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-658924166434053567706424004205287909727987352748273552677154399135 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33211359673097417959191230467187158550372321991806243928956262055038437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH3)) = N3.frac (33211359673097417959191230467187158550372321991806243928956262055038437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33211359673097417959191230467187158550372321991806243928956262055038437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33211359673097417959191230467187158550372321991806243928956262055038437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH3)) = q11EdgeS000G019082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F00AtanDown ^ 2) 2 3 q11EdgeS000G019082F00AtanH3 q11EdgeS000G019082F00AtanH2 q11EdgeS000G019082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_76d03e0bcf38ac66 : q11EdgeS000G019082F00AtanH1 = N3.frac (12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanH1_exact : hsum (-q11EdgeS000G019082F00AtanDown ^ 2) 1 5 = q11EdgeS000G019082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge8 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (-10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F00AtanH1 = N3.frac (12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_76d03e0bcf38ac66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F00AtanH2 = N3.frac (33211359673097417959191230467187158550372321991806243928956262055038437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b17ac6c46a94d6c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10493740484489644281 : Int) * (33211359673097417959191230467187158550372321991806243928956262055038437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-348511389546529132842399855310880796668579938899330756085246003192174286537370385912228797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH2) = N3.frac (-348511389546529132842399855310880796668579938899330756085246003192174286537370385912228797) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-348511389546529132842399855310880796668579938899330756085246003192174286537370385912228797 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH2)) = N3.frac (12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH2)) = q11EdgeS000G019082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F00AtanDown ^ 2) 1 4 q11EdgeS000G019082F00AtanH2 q11EdgeS000G019082F00AtanH1 q11EdgeS000G019082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d49ac1c58cde655 : q11EdgeS000G019082F00AtanH0 = N3.frac (948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanH0_exact : hsum (-q11EdgeS000G019082F00AtanDown ^ 2) 0 6 = q11EdgeS000G019082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge8 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (-10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F00AtanH0 = N3.frac (948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0d49ac1c58cde655
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F00AtanH1 = N3.frac (12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_76d03e0bcf38ac66
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10493740484489644281 : Int) * (12547096080051794704015098241035836829687039565165469311650369430013412283682541998931991149769 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-43888656699340278913711637739934010541960485718264023805809697802806119735735226885407742200126673374207668440363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH1) = N3.frac (-43888656699340278913711637739934010541960485718264023805809697802806119735735226885407742200126673374207668440363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-43888656699340278913711637739934010541960485718264023805809697802806119735735226885407742200126673374207668440363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH1)) = N3.frac (948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F00AtanDown ^ 2)) * q11EdgeS000G019082F00AtanH1)) = q11EdgeS000G019082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F00AtanDown ^ 2) 0 5 q11EdgeS000G019082F00AtanH1 q11EdgeS000G019082F00AtanH0 q11EdgeS000G019082F00AtanH1_exact hBridge33
theorem q11EdgeS000G019082F00AtanP0_exact : (q11EdgeS000G019082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c5886e721777f39 : q11EdgeS000G019082F00AtanP1 = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanP1_exact : (q11EdgeS000G019082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G019082F00AtanP1 = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c5886e721777f39
  have hBridge2 : q11EdgeS000G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge10 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10493740484489644281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F00AtanP0 * (q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10493740484489644281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (10493740484489644281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F00AtanP0 * (q11EdgeS000G019082F00AtanDown ^ 2)) = q11EdgeS000G019082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00AtanDown ^ 2) 0 q11EdgeS000G019082F00AtanP0 q11EdgeS000G019082F00AtanP1 q11EdgeS000G019082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_343e7cf3032914bd : q11EdgeS000G019082F00AtanP2 = N3.frac (110118589355816954284817295529916006961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanP2_exact : (q11EdgeS000G019082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G019082F00AtanP2 = N3.frac (110118589355816954284817295529916006961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_343e7cf3032914bd
  have hBridge2 : q11EdgeS000G019082F00AtanP1 = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c5886e721777f39
  have hBridge3 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge10 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10493740484489644281 : Int) * (10493740484489644281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (110118589355816954284817295529916006961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F00AtanP1 * (q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (110118589355816954284817295529916006961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110118589355816954284817295529916006961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (110118589355816954284817295529916006961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F00AtanP1 * (q11EdgeS000G019082F00AtanDown ^ 2)) = q11EdgeS000G019082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00AtanDown ^ 2) 1 q11EdgeS000G019082F00AtanP1 q11EdgeS000G019082F00AtanP2 q11EdgeS000G019082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8adb4686db99e4e1 : q11EdgeS000G019082F00AtanP3 = N3.frac (1155555899218026791582027766394071069252381746342809840041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanP3_exact : (q11EdgeS000G019082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G019082F00AtanP3 = N3.frac (1155555899218026791582027766394071069252381746342809840041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8adb4686db99e4e1
  have hBridge2 : q11EdgeS000G019082F00AtanP2 = N3.frac (110118589355816954284817295529916006961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_343e7cf3032914bd
  have hBridge3 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge10 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110118589355816954284817295529916006961 : Int) * (10493740484489644281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1155555899218026791582027766394071069252381746342809840041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F00AtanP2 * (q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (1155555899218026791582027766394071069252381746342809840041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1155555899218026791582027766394071069252381746342809840041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1155555899218026791582027766394071069252381746342809840041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F00AtanP2 * (q11EdgeS000G019082F00AtanDown ^ 2)) = q11EdgeS000G019082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00AtanDown ^ 2) 2 q11EdgeS000G019082F00AtanP2 q11EdgeS000G019082F00AtanP3 q11EdgeS000G019082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24f4b5cf5c194716 : q11EdgeS000G019082F00AtanP4 = N3.frac (12126103721715043022848874369624477115184946836387146228477355423490600455521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanP4_exact : (q11EdgeS000G019082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G019082F00AtanP4 = N3.frac (12126103721715043022848874369624477115184946836387146228477355423490600455521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_24f4b5cf5c194716
  have hBridge2 : q11EdgeS000G019082F00AtanP3 = N3.frac (1155555899218026791582027766394071069252381746342809840041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8adb4686db99e4e1
  have hBridge3 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge10 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1155555899218026791582027766394071069252381746342809840041 : Int) * (10493740484489644281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (12126103721715043022848874369624477115184946836387146228477355423490600455521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F00AtanP3 * (q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (12126103721715043022848874369624477115184946836387146228477355423490600455521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12126103721715043022848874369624477115184946836387146228477355423490600455521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (12126103721715043022848874369624477115184946836387146228477355423490600455521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F00AtanP3 * (q11EdgeS000G019082F00AtanDown ^ 2)) = q11EdgeS000G019082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00AtanDown ^ 2) 3 q11EdgeS000G019082F00AtanP3 q11EdgeS000G019082F00AtanP4 q11EdgeS000G019082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c18398eedb282a28 : q11EdgeS000G019082F00AtanP5 = N3.frac (127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanP5_exact : (q11EdgeS000G019082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G019082F00AtanP5 = N3.frac (127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c18398eedb282a28
  have hBridge2 : q11EdgeS000G019082F00AtanP4 = N3.frac (12126103721715043022848874369624477115184946836387146228477355423490600455521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_24f4b5cf5c194716
  have hBridge3 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge10 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12126103721715043022848874369624477115184946836387146228477355423490600455521 : Int) * (10493740484489644281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F00AtanP4 * (q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F00AtanP4 * (q11EdgeS000G019082F00AtanDown ^ 2)) = q11EdgeS000G019082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00AtanDown ^ 2) 4 q11EdgeS000G019082F00AtanP4 q11EdgeS000G019082F00AtanP5 q11EdgeS000G019082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ab72b649b2431ad : q11EdgeS000G019082F00AtanP6 = N3.frac (1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanP6_exact : (q11EdgeS000G019082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G019082F00AtanP6 = N3.frac (1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5ab72b649b2431ad
  have hBridge2 : q11EdgeS000G019082F00AtanP5 = N3.frac (127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c18398eedb282a28
  have hBridge3 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3239404341 : Int) * (3239404341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10493740484489644281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F00AtanDown ^ 2) = (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanDown) := pow_two q11EdgeS000G019082F00AtanDown
  have hBridge10 : (q11EdgeS000G019082F00AtanDown ^ 2) = N3.frac (10493740484489644281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127248185543681694218821556314165259043321913101449208150726747137424935014686064582465852525401 : Int) * (10493740484489644281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F00AtanP5 * (q11EdgeS000G019082F00AtanDown ^ 2)) = N3.frac (1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F00AtanP5 * (q11EdgeS000G019082F00AtanDown ^ 2)) = q11EdgeS000G019082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F00AtanDown ^ 2) 5 q11EdgeS000G019082F00AtanP5 q11EdgeS000G019082F00AtanP6 q11EdgeS000G019082F00AtanP5_exact hBridge19
def q11EdgeS000G019082F00AtanSeries : QI := ⟨((3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Rat) / (5005 * 2 ^ 494)), ((3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G019082F00AtanShifted : QI := ⟨((3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Rat) / (5005 * 2 ^ 494)), ((3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G019082F00AtanPositive : QI := ⟨((7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G019082F00AtanValue : QI := ⟨((857075904315 : Rat) / 549755813888), ((214268976079 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_046319a91bb2afe4 : q11EdgeS000G019082F00AtanSeries.lo = N3.frac (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_574bd8ab95ba5aff : q11EdgeS000G019082F00AtanSeries.hi = N3.frac (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanSeries_exact : atser q11EdgeS000G019082F00AtanRatio = q11EdgeS000G019082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082F00AtanRatio q11EdgeS000G019082F00AtanDown q11EdgeS000G019082F00AtanUp q11EdgeS000G019082F00AtanH0 q11EdgeS000G019082F00AtanP6 q11EdgeS000G019082F00AtanSeries
    q11EdgeS000G019082F00AtanDown_exact q11EdgeS000G019082F00AtanUp_exact q11EdgeS000G019082F00AtanH0_exact q11EdgeS000G019082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F00AtanDown = N3.frac (3239404341) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G019082F00AtanUp = N3.frac (12957617365) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082F00AtanH0 = N3.frac (948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0d49ac1c58cde655
  have hBridge7 : q11EdgeS000G019082F00AtanP6 = N3.frac (1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5ab72b649b2431ad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3239404341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3239404341 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3239404341 : Int) * (948066885444042815766550690771965773174189265709856546423700000341859874006915895110270374015968155933535278348317397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (3071171984265782009984027550283254566723890056496111742972201806389122359871716414642110523271020847648859088158182685887620377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanH0) = N3.frac (3071171984265782009984027550283254566723890056496111742972201806389122359871716414642110523271020847648859088158182685887620377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3239404341 : Int) * (1335309436217582491352847137524478539098004727736453660633127618040609089804253530956398155726575169600936006881681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4325607184261499343014007980006219773315414739467991092200294414287738999795957728444734067385061613468083338355723304777221 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanP6) = N3.frac (4325607184261499343014007980006219773315414739467991092200294414287738999795957728444734067385061613468083338355723304777221) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4325607184261499343014007980006219773315414739467991092200294414287738999795957728444734067385061613468083338355723304777221 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4325607184261499343014007980006219773315414739467991092200294414287738999795957728444734067385061613468083338355723304777221 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanP6) / (13 : Rat)) = N3.frac (4325607184261499343014007980006219773315414739467991092200294414287738999795957728444734067385061613468083338355723304777221) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3071171984265782009984027550283254566723890056496111742972201806389122359871716414642110523271020847648859088158182685887620377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4325607184261499343014007980006219773315414739467991092200294414287738999795957728444734067385061613468083338355723304777221 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanH0) - ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanP6) / (13 : Rat))) = N3.frac (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3071171984265782009984027550283254566723890056496111742972201806389122359871716414642110523271020847648859088158182685887620377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4325607184261499343014007980006219773315414739467991092200294414287738999795957728444734067385061613468083338355723304777221 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3016665525457997994884399909506273128064145017320604563561499785846610767510617414525244159437113113907706468865501158606873438589073387634466868575621 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanH0) + ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanP6) / (13 : Rat))) = N3.frac (3016665525457997994884399909506273128064145017320604563561499785846610767510617414525244159437113113907706468865501158606873438589073387634466868575621) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12957617365 : Int) * 274877906944 - (3239404341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G019082F00AtanUp - q11EdgeS000G019082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3016665525457997994884399909506273128064145017320604563561499785846610767510617414525244159437113113907706468865501158606873438589073387634466868575621 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanH0) + ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F00AtanUp - q11EdgeS000G019082F00AtanDown)) = N3.frac (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082F00AtanSeries.lo = N3.frac (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_046319a91bb2afe4
  have hBridge52 : q11EdgeS000G019082F00AtanSeries.hi = N3.frac (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_574bd8ab95ba5aff
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanH0) - ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanP6) / (13 : Rat))) = q11EdgeS000G019082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanH0) + ((q11EdgeS000G019082F00AtanDown * q11EdgeS000G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F00AtanUp - q11EdgeS000G019082F00AtanDown)) = q11EdgeS000G019082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a727fbd95a8bd86f : q11EdgeS000G019082F00AtanShifted.lo = N3.frac (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85125a618ebf8290 : q11EdgeS000G019082F00AtanShifted.hi = N3.frac (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanShifted_exact : atanS q11EdgeS000G019082F00AtanReduced = q11EdgeS000G019082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082F00AtanReduced q11EdgeS000G019082F00AtanRatio q11EdgeS000G019082F00AtanIndex q11EdgeS000G019082F00AtanSeries q11EdgeS000G019082F00AtanShifted
    q11EdgeS000G019082F00AtanIndex_exact q11EdgeS000G019082F00AtanRatio_exact q11EdgeS000G019082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F00AtanSeries.lo = N3.frac (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_046319a91bb2afe4
  have hBridge5 : q11EdgeS000G019082F00AtanSeries.hi = N3.frac (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_574bd8ab95ba5aff
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082F00AtanSeries.lo) = N3.frac (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082F00AtanSeries.hi) = N3.frac (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082F00AtanShifted.lo = N3.frac (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a727fbd95a8bd86f
  have hBridge17 : q11EdgeS000G019082F00AtanShifted.hi = N3.frac (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85125a618ebf8290
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082F00AtanSeries.lo) = q11EdgeS000G019082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082F00AtanSeries.hi) = q11EdgeS000G019082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_04871cf92d887500 : q11EdgeS000G019082F00AtanPositive.lo = N3.frac (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29ab44668c5ae068 : q11EdgeS000G019082F00AtanPositive.hi = N3.frac (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F00AtanPositive_exact : atanP q11EdgeS000G019082F00AtanMagnitude = q11EdgeS000G019082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082F00AtanMagnitude q11EdgeS000G019082F00AtanReduced q11EdgeS000G019082F00AtanShifted q11EdgeS000G019082F00AtanPositive
    q11EdgeS000G019082F00AtanReduced_exact q11EdgeS000G019082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F00AtanMagnitude = N3.frac (908274455901062762301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (908274455901062762301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897570546488562762300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082F00AtanShifted.lo = N3.frac (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a727fbd95a8bd86f
  have hBridge24 : q11EdgeS000G019082F00AtanShifted.hi = N3.frac (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85125a618ebf8290
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (3016665525690818975050768708687032530206830629764762964216861506915977708112159791293727782236958631272339214185924609527792620704743191228144715185541 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F00AtanShifted.hi) = N3.frac (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (3016665525457997994884396578788741246709650896534459958772274332977261377157476420298545157878083271020255566420269272109431068164902853727522190115451 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F00AtanShifted.lo) = N3.frac (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082F00AtanPositive.lo = N3.frac (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04871cf92d887500
  have hBridge46 : q11EdgeS000G019082F00AtanPositive.hi = N3.frac (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29ab44668c5ae068
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F00AtanShifted.hi) = q11EdgeS000G019082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F00AtanShifted.lo) = q11EdgeS000G019082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082F00AtanValue_exact : atanI q11EdgeS000G019082F00AtanArgument = q11EdgeS000G019082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082F00AtanArgument q11EdgeS000G019082F00AtanMagnitude q11EdgeS000G019082F00AtanPositive q11EdgeS000G019082F00AtanValue
    q11EdgeS000G019082F00AtanMagnitude_exact q11EdgeS000G019082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F00AtanArgument = N3.frac (908274455901062762301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (908274455901062762301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908274455901062762301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F00AtanPositive.lo = N3.frac (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04871cf92d887500
  have hBridge10 : q11EdgeS000G019082F00AtanPositive.hi = N3.frac (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29ab44668c5ae068
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1714151808630 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1214847053829403447107360137557510145645482992677600919359349141238095933323163261148615631747633171554377423916427485695557324263736186712454501165709442032894738432 rfl
  have hInt13 : (7612047276291816021670912487720458170834355675398467716623972225147570781640688991755276000315294840046230318566409692797868900996823737221414061514512625847751869007 : Int) * 1099511627776 < ((1714151808630 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3667762788149203152287919279665864029439433789834330521281301040925962051924626404070800632575109739587789385540647560426854275197150647024414977234290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G019082F00AtanPositive.lo) = N3.frac (1714151808630) 1099511627776 := root129_rdn_cert (1714151808630 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1714151808632 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1214847080671904773061773731368108736002634242120628661543938810219369366899237494531082210016019866132747498470713885982803233313119923322995892598469607343075098623 rfl
  have hInt17 : (7612047276296256729477429497537847299173914388563348606615695239959535276088969058671711193202480355149596451397225512635759787849815905998714628977417836688799497649 : Int) * 1099511627776 ≤ (1714151808632 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3667762761306701826333505685855265439082282540391302779096711371944688618348552170688334054306723045009419310986361160139608366147766910413873585801530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G019082F00AtanPositive.hi) = N3.frac (1714151808632) 1099511627776 := root129_rup_cert (1714151808632 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082F00AtanValue.lo = N3.frac (857075904315) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G019082F00AtanValue.hi = N3.frac (214268976079) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714151808630 : Int) * 549755813888 = (857075904315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082F00AtanPositive.lo) = q11EdgeS000G019082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714151808632 : Int) * 137438953472 = (214268976079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082F00AtanPositive.hi) = q11EdgeS000G019082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082F00 : EV := ⟨⟨((34010944257 : Rat) / 137438953472), ((68021888515 : Rat) / 274877906944)⟩, ⟨((2345891324443 : Rat) / 2199023255552), ((2345891324445 : Rat) / 2199023255552)⟩, ⟨((857075904315 : Rat) / 549755813888), ((214268976079 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G019082F00AtU_exact : edge q11EdgeS000G019082F00U q11EdgeS000G019082Y = q11EdgeS000G019082F00 := by
  refine q11Edge082_exact q11EdgeS000G019082F00U q11EdgeS000G019082Y q11EdgeS000G019082F00LogArgument q11EdgeS000G019082F00AtanArgument q11EdgeS000G019082F00LogValue q11EdgeS000G019082F00AtanValue q11EdgeS000G019082F00
    q11EdgeS000G019082F00LogArgument_exact q11EdgeS000G019082F00AtanArgument_exact q11EdgeS000G019082F00LogValue_exact q11EdgeS000G019082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F00U = N3.frac (908274455901062762301) (312569913953867245000) := rfl
  have hBridge5 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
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
  have hInt17 : 0 < (312569913953867245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312569913953867244999 rfl
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (908274455901062762301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908274455901062762301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082F00LogValue.lo = N3.frac (2345891324443) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082F00LogValue.hi = N3.frac (2345891324445) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345891324443 : Int) * (2199023255552 : Int) = (2345891324443 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.lo) = N3.frac (2345891324443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345891324445 : Int) * (2199023255552 : Int) = (2345891324445 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.hi) = N3.frac (2345891324445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082F00AtanValue.lo = N3.frac (857075904315) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G019082F00AtanValue.hi = N3.frac (214268976079) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345891324443 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146868068891 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.lo) - (1 : Rat)) = N3.frac (146868068891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7086067111035481045776465920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908274455901062762301 : Int) * (146868068891 : Int) * (7086067111035481045776465920000 : Int) = (1375221807847554920141629130703 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.lo) - (1 : Rat))) = N3.frac (1375221807847554920141629130703) (7086067111035481045776465920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (857075904315 : Int) * (1073982046516315096000495616 : Int) = (57337892746401736655859375 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082F00AtanValue.lo) = N3.frac (57337892746401736655859375) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7086067111035481045776465920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1375221807847554920141629130703 : Int) * 1073982046516315096000495616 + (57337892746401736655859375 : Int) * 7086067111035481045776465920000) * (687348509770441661440317194240000 : Int) = (170092766718909938713488025678191 : Int) * 7086067111035481045776465920000 * 1073982046516315096000495616 := rfl
  have hBridge57 : ((q11EdgeS000G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F00AtanValue.lo)) = N3.frac (170092766718909938713488025678191) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345891324445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146868068893 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.hi) - (1 : Rat)) = N3.frac (146868068893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (52872962290033973956947476480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908274455901062762301 : Int) * (146868068893 : Int) * (52872962290033973956947476480000 : Int) = (10261270412540721243503088554061 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.hi) - (1 : Rat))) = N3.frac (10261270412540721243503088554061) (52872962290033973956947476480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268495511629078774000123904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (214268976079 : Int) * (268495511629078774000123904 : Int) = (14334473186617159022421875 : Int) * 62513982790773449 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082F00AtanValue.hi) = N3.frac (14334473186617159022421875) (268495511629078774000123904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (52872962290033973956947476480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268495511629078774000123904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10261270412540721243503088554061 : Int) * 268495511629078774000123904 + (14334473186617159022421875 : Int) * 52872962290033973956947476480000) * (687348509770441661440317194240000 : Int) = (170092766720769303262940151202793 : Int) * 52872962290033973956947476480000 * 268495511629078774000123904 := rfl
  have hBridge77 : ((q11EdgeS000G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F00AtanValue.hi)) = N3.frac (170092766720769303262940151202793) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (272087554056 : Int) * 687348509770441661440317194240000 ≤ (170092766718909938713488025678191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556015647074862994550020915593216 rfl
  have hInt80 : (170092766718909938713488025678191 : Int) * 1099511627776 < ((272087554056 : Int)+1) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131332862695578666890296278646783 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F00AtanValue.lo))) = N3.frac (272087554056) 1099511627776 := root129_rdn_cert (272087554056 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((272087554060 : Int)-1) * 687348509770441661440317194240000 < (170092766720769303262940151202793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538363060160633394767292287418367 rfl
  have hInt84 : (170092766720769303262940151202793 : Int) * 1099511627776 ≤ (272087554060 : Int) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148985449609808266673024906821632 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F00AtanValue.hi))) = N3.frac (272087554060) 1099511627776 := root129_rup_cert (272087554060 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082F00.g.lo = N3.frac (34010944257) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (272087554056 : Int) * 137438953472 = (34010944257 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F00AtanValue.lo))) = q11EdgeS000G019082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082F00.g.hi = N3.frac (68021888515) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (272087554060 : Int) * 274877906944 = (68021888515 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F00AtanValue.hi))) = q11EdgeS000G019082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082F00.l.lo = N3.frac (2345891324443) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345891324443 : Int) * 2199023255552 = (2345891324443 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.lo) = q11EdgeS000G019082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082F00.l.hi = N3.frac (2345891324445) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345891324445 : Int) * 2199023255552 = (2345891324445 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F00LogValue.hi) = q11EdgeS000G019082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082F00.a.lo = N3.frac (857075904315) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857075904315 : Int) * 549755813888 = (857075904315 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G019082F00AtanValue.lo = q11EdgeS000G019082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082F00.a.hi = N3.frac (214268976079) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214268976079 : Int) * 137438953472 = (214268976079 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G019082F00AtanValue.hi = q11EdgeS000G019082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082F00_exact : edge (q11EdgeS000G019082X + frequencyEdge 0) q11EdgeS000G019082Y = q11EdgeS000G019082F00 := by
  rw [q11EdgeS000G019082F00U_exact]
  exact q11EdgeS000G019082F00AtU_exact

end Li2Lean.P0.Q11Data
end
