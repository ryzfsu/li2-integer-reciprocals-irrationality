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
def q11EdgeS000G019082F04U : Rat := ((2158554111716531742301 : Rat) / 312569913953867245000)
def q11EdgeS000G019082F04LogArgument : Rat := ((4659470426885056403620206286546906672774601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082F04AtanArgument : Rat := ((2158554111716531742301 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082F04U_exact : q11EdgeS000G019082X + frequencyEdge 4 = q11EdgeS000G019082F04U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 2 + (9 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (2158554111716531742301 : Int) * 312569913953867245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G019082X + frequencyEdge 4) = N3.frac (2158554111716531742301) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082F04U = N3.frac (2158554111716531742301) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2158554111716531742301 : Int) * 312569913953867245000 = (2158554111716531742301 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X + frequencyEdge 4) = q11EdgeS000G019082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082F04LogArgument_exact : q11EdgeS000G019082F04U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082F04LogArgument := by
  have hBridge1 : q11EdgeS000G019082F04U = N3.frac (2158554111716531742301) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2158554111716531742301 : Int) * (2158554111716531742301 : Int) * (97699951109127973476262091083890025000000 : Int) = (4659355853208345397525050036546906672774601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082F04U * q11EdgeS000G019082F04U) = N3.frac (4659355853208345397525050036546906672774601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04U ^ 2) = (q11EdgeS000G019082F04U * q11EdgeS000G019082F04U) := pow_two q11EdgeS000G019082F04U
  have hBridge8 : (q11EdgeS000G019082F04U ^ 2) = N3.frac (4659355853208345397525050036546906672774601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4659355853208345397525050036546906672774601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (4659470426885056403620206286546906672774601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082F04U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (4659470426885056403620206286546906672774601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082F04LogArgument = N3.frac (4659470426885056403620206286546906672774601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4659470426885056403620206286546906672774601 : Int) * 97699951109127973476262091083890025000000 = (4659470426885056403620206286546906672774601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082F04U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082F04AtanArgument_exact : q11EdgeS000G019082F04U / q11EdgeS000G019082Y = q11EdgeS000G019082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G019082F04U = N3.frac (2158554111716531742301) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2158554111716531742301 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (2158554111716531742301 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082F04U / q11EdgeS000G019082Y) = N3.frac (2158554111716531742301) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082F04AtanArgument = N3.frac (2158554111716531742301) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2158554111716531742301 : Int) * 10703909412500000000 = (2158554111716531742301 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082F04U / q11EdgeS000G019082Y) = q11EdgeS000G019082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082F04LogK : Int := 6
def q11EdgeS000G019082F04LogDown : Rat := ((12802125841 : Rat) / 17179869184)
def q11EdgeS000G019082F04LogUp : Rat := ((819336053825 : Rat) / 1099511627776)
def q11EdgeS000G019082F04LogY : Rat := ((-4377743343 : Rat) / 29981995025)
theorem q11EdgeS000G019082F04LogK_exact : logRed q11EdgeS000G019082F04LogArgument = q11EdgeS000G019082F04LogK := by
  have hBridge1 : q11EdgeS000G019082F04LogArgument = N3.frac (4659470426885056403620206286546906672774601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (33863068025703968223097345357661921385401 : Int) * 4659470426885056403620206286546906672774601 + (-1614985086871993653753378563075006773094901 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082F04LogArgument.num = (4659470426885056403620206286546906672774601 : Int) ∧ q11EdgeS000G019082F04LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (33863068025703968223097345357661921385401) (-1614985086871993653753378563075006773094901) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4659470426885056403620206286546906672774601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4659470426885056403620206286546906672774601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4659470426885056403620206286546906672774601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3126398435492095151240386914684480800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4659470426885056403620206286546906672774601 : Int) * 1 * (3126398435492095151240386914684480800000000 : Int) = (4659470426885056403620206286546906672774601 : Int) * 97699951109127973476262091083890025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082F04LogArgument / pow2z (5 : Int)) = N3.frac (4659470426885056403620206286546906672774601) (3126398435492095151240386914684480800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3126398435492095151240386914684480800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126398435492095151240386914684480799999999 rfl
  have hInt41 : (4 : Int) * 3126398435492095151240386914684480800000000 < (4659470426885056403620206286546906672774601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1472817538686788605899071200902796818323802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G019082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G019082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4659470426885056403620206286546906672774601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G019082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G019082F04LogDown_exact : rdn (q11EdgeS000G019082F04LogArgument / pow2z q11EdgeS000G019082F04LogK) = q11EdgeS000G019082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogArgument = N3.frac (4659470426885056403620206286546906672774601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252796870984190302480773829368961600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4659470426885056403620206286546906672774601 : Int) * 1 * (6252796870984190302480773829368961600000000 : Int) = (4659470426885056403620206286546906672774601 : Int) * 97699951109127973476262091083890025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F04LogArgument / pow2z q11EdgeS000G019082F04LogK) = N3.frac (4659470426885056403620206286546906672774601) (6252796870984190302480773829368961600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252796870984190302480773829368961600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819336053824 : Int) * 6252796870984190302480773829368961600000000 ≤ (4659470426885056403620206286546906672774601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3280630067579326421079532507368569458917376 rfl
  have hInt18 : (4659470426885056403620206286546906672774601 : Int) * 1099511627776 < ((819336053824 : Int)+1) * 6252796870984190302480773829368961600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2972166803404863881401241322000392141082623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082F04LogArgument / pow2z q11EdgeS000G019082F04LogK)) = N3.frac (819336053824) 1099511627776 := root129_rdn_cert (819336053824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F04LogDown = N3.frac (12802125841) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819336053824 : Int) * 17179869184 = (12802125841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082F04LogArgument / pow2z q11EdgeS000G019082F04LogK)) = q11EdgeS000G019082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F04LogUp_exact : rup (q11EdgeS000G019082F04LogArgument / pow2z q11EdgeS000G019082F04LogK) = q11EdgeS000G019082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogArgument = N3.frac (4659470426885056403620206286546906672774601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252796870984190302480773829368961600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4659470426885056403620206286546906672774601 : Int) * 1 * (6252796870984190302480773829368961600000000 : Int) = (4659470426885056403620206286546906672774601 : Int) * 97699951109127973476262091083890025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F04LogArgument / pow2z q11EdgeS000G019082F04LogK) = N3.frac (4659470426885056403620206286546906672774601) (6252796870984190302480773829368961600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252796870984190302480773829368961600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819336053825 : Int)-1) * 6252796870984190302480773829368961600000000 < (4659470426885056403620206286546906672774601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3280630067579326421079532507368569458917375 rfl
  have hInt18 : (4659470426885056403620206286546906672774601 : Int) * 1099511627776 ≤ (819336053825 : Int) * 6252796870984190302480773829368961600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2972166803404863881401241322000392141082624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082F04LogArgument / pow2z q11EdgeS000G019082F04LogK)) = N3.frac (819336053825) 1099511627776 := root129_rup_cert (819336053825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F04LogUp = N3.frac (819336053825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819336053825 : Int) * 1099511627776 = (819336053825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082F04LogArgument / pow2z q11EdgeS000G019082F04LogK)) = q11EdgeS000G019082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F04LogY_exact : logCoordinate q11EdgeS000G019082F04LogDown = q11EdgeS000G019082F04LogY := by
  have hBridge1 : q11EdgeS000G019082F04LogDown = N3.frac (12802125841) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12802125841 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-4377743343 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082F04LogDown - (1 : Rat)) = N3.frac (-4377743343) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((12802125841 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (29981995025 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082F04LogDown + (1 : Rat)) = N3.frac (29981995025) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4377743343 : Int) * 17179869184 * (29981995025 : Int) = (-4377743343 : Int) * 17179869184 * (29981995025 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082F04LogDown - (1 : Rat)) / (q11EdgeS000G019082F04LogDown + (1 : Rat))) = N3.frac (-4377743343) (29981995025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082F04LogDown = ((q11EdgeS000G019082F04LogDown - (1 : Rat)) / (q11EdgeS000G019082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082F04LogDown = N3.frac (-4377743343) (29981995025) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt23 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4377743343 : Int) * 29981995025 = (-4377743343 : Int) * 29981995025 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082F04LogDown = q11EdgeS000G019082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082F04LogH0 : Rat := ((45520940446683208277981365784767681445923369565479113302495633520372889934675368917179413342130038526755868 : Rat) / 45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125)
def q11EdgeS000G019082F04LogH1 : Rat := ((50930746812822243716238828756829410018450638641516347610522456901559821427771026605421 : Rat) / 150832941978522441908687090313592857285139497380829456393219730894260221959075927734375)
def q11EdgeS000G019082F04LogH2 : Rat := ((11359454990658226406170541832254574172284215557101256555754476768 : Rat) / 55931168390858693483092563245411147034147574164656608319580078125)
def q11EdgeS000G019082F04LogH3 : Rat := ((9038590947507076296717134814898002183708407 : Rat) / 62220405367655789183244542778433069717578125)
def q11EdgeS000G019082F04LogH4 : Rat := ((10060602013464999597716 : Rat) / 88993082542233350311875)
def q11EdgeS000G019082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F04LogP1 : Rat := ((19164636777180815649 : Rat) / 898920025679124750625)
def q11EdgeS000G019082F04LogP2 : Rat := ((367283302801271480202397740844923291201 : Rat) / 808057212566958301081097958161468437890625)
def q11EdgeS000G019082F04LogP3 : Rat := ((7038851092509685100610974568496319159161573712430724804449 : Rat) / 726378810270892123157046275914430480962955508631904004150390625)
def q11EdgeS000G019082F04LogP4 : Rat := ((134897024516610474736364526135468867409922768957321224898783939493929844022401 : Rat) / 652956458781482432505138919106462585649954534116144832871081086122338623199462890625)
def q11EdgeS000G019082F04LogP5 : Rat := ((2585252477183295244552100811123638196196504897869172424606817879983859234339951472748956207353249 : Rat) / 586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625)
def q11EdgeS000G019082F04LogP6 : Rat := ((49545424702524787518283155319073909091346226344250631147813974836728026193616580932021780831978121946543629290193601 : Rat) / 527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625)
theorem q11EdgeS000G019082F04LogH6_exact : hsum (q11EdgeS000G019082F04LogY ^ 2) 6 0 = q11EdgeS000G019082F04LogH6 := by
  have hBridge1 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt2 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge6 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge8 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082F04LogH5_exact : hsum (q11EdgeS000G019082F04LogY ^ 2) 5 1 = q11EdgeS000G019082F04LogH5 := by
  have hBridge1 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt2 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge6 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge8 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19164636777180815649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898920025679124750625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH6)) = q11EdgeS000G019082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 5 0 q11EdgeS000G019082F04LogH6 q11EdgeS000G019082F04LogH5 q11EdgeS000G019082F04LogH6_exact hBridge32
theorem q11EdgeS000G019082F04LogH4_exact : hsum (q11EdgeS000G019082F04LogY ^ 2) 4 2 = q11EdgeS000G019082F04LogH4 := by
  have hBridge1 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt2 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge6 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge8 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogH4 = N3.frac (10060602013464999597716) (88993082542233350311875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9888120282470372256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19164636777180815649 : Int) * (1 : Int) * (9888120282470372256875 : Int) = (19164636777180815649 : Int) * 898920025679124750625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH5) = N3.frac (19164636777180815649) (9888120282470372256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9888120282470372256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88993082542233350311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9888120282470372256875 + (19164636777180815649 : Int) * 9) * (88993082542233350311875 : Int) = (10060602013464999597716 : Int) * 9 * 9888120282470372256875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH5)) = N3.frac (10060602013464999597716) (88993082542233350311875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88993082542233350311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88993082542233350311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10060602013464999597716 : Int) * 88993082542233350311875 = (10060602013464999597716 : Int) * 88993082542233350311875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH5)) = q11EdgeS000G019082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 4 1 q11EdgeS000G019082F04LogH5 q11EdgeS000G019082F04LogH4 q11EdgeS000G019082F04LogH5_exact hBridge32
theorem q11EdgeS000G019082F04LogH3_exact : hsum (q11EdgeS000G019082F04LogY ^ 2) 3 3 = q11EdgeS000G019082F04LogH3 := by
  have hBridge1 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt2 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge6 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge8 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogH3 = N3.frac (9038590947507076296717134814898002183708407) (62220405367655789183244542778433069717578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F04LogH4 = N3.frac (10060602013464999597716) (88993082542233350311875) := rfl
  have hInt19 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88993082542233350311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8888629338236541311892077539776152816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19164636777180815649 : Int) * (10060602013464999597716 : Int) * (8888629338236541311892077539776152816796875 : Int) = (21423087038647854975008182160264195273076 : Int) * 898920025679124750625 * 88993082542233350311875 := rfl
  have hBridge23 : ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH4) = N3.frac (21423087038647854975008182160264195273076) (8888629338236541311892077539776152816796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8888629338236541311892077539776152816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62220405367655789183244542778433069717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8888629338236541311892077539776152816796875 + (21423087038647854975008182160264195273076 : Int) * 7) * (62220405367655789183244542778433069717578125 : Int) = (9038590947507076296717134814898002183708407 : Int) * 7 * 8888629338236541311892077539776152816796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH4)) = N3.frac (9038590947507076296717134814898002183708407) (62220405367655789183244542778433069717578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62220405367655789183244542778433069717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62220405367655789183244542778433069717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9038590947507076296717134814898002183708407 : Int) * 62220405367655789183244542778433069717578125 = (9038590947507076296717134814898002183708407 : Int) * 62220405367655789183244542778433069717578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH4)) = q11EdgeS000G019082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 3 2 q11EdgeS000G019082F04LogH4 q11EdgeS000G019082F04LogH3 q11EdgeS000G019082F04LogH4_exact hBridge32
theorem q11EdgeS000G019082F04LogH2_exact : hsum (q11EdgeS000G019082F04LogY ^ 2) 2 4 = q11EdgeS000G019082F04LogH2 := by
  have hBridge1 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt2 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge6 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge8 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogH2 = N3.frac (11359454990658226406170541832254574172284215557101256555754476768) (55931168390858693483092563245411147034147574164656608319580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F04LogH3 = N3.frac (9038590947507076296717134814898002183708407) (62220405367655789183244542778433069717578125) := rfl
  have hInt19 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62220405367655789183244542778433069717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55931168390858693483092563245411147034147574164656608319580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19164636777180815649 : Int) * (9038590947507076296717134814898002183708407 : Int) * (55931168390858693483092563245411147034147574164656608319580078125 : Int) = (173221312486487709552029183172344765454700724169934891838461143 : Int) * 898920025679124750625 * 62220405367655789183244542778433069717578125 := rfl
  have hBridge23 : ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH3) = N3.frac (173221312486487709552029183172344765454700724169934891838461143) (55931168390858693483092563245411147034147574164656608319580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55931168390858693483092563245411147034147574164656608319580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55931168390858693483092563245411147034147574164656608319580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55931168390858693483092563245411147034147574164656608319580078125 + (173221312486487709552029183172344765454700724169934891838461143 : Int) * 5) * (55931168390858693483092563245411147034147574164656608319580078125 : Int) = (11359454990658226406170541832254574172284215557101256555754476768 : Int) * 5 * 55931168390858693483092563245411147034147574164656608319580078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH3)) = N3.frac (11359454990658226406170541832254574172284215557101256555754476768) (55931168390858693483092563245411147034147574164656608319580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55931168390858693483092563245411147034147574164656608319580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55931168390858693483092563245411147034147574164656608319580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11359454990658226406170541832254574172284215557101256555754476768 : Int) * 55931168390858693483092563245411147034147574164656608319580078125 = (11359454990658226406170541832254574172284215557101256555754476768 : Int) * 55931168390858693483092563245411147034147574164656608319580078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH3)) = q11EdgeS000G019082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 2 3 q11EdgeS000G019082F04LogH3 q11EdgeS000G019082F04LogH2 q11EdgeS000G019082F04LogH3_exact hBridge32
theorem q11EdgeS000G019082F04LogH1_exact : hsum (q11EdgeS000G019082F04LogY ^ 2) 1 5 = q11EdgeS000G019082F04LogH1 := by
  have hBridge1 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt2 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge6 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge8 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogH1 = N3.frac (50930746812822243716238828756829410018450638641516347610522456901559821427771026605421) (150832941978522441908687090313592857285139497380829456393219730894260221959075927734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F04LogH2 = N3.frac (11359454990658226406170541832254574172284215557101256555754476768) (55931168390858693483092563245411147034147574164656608319580078125) := rfl
  have hInt19 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55931168390858693483092563245411147034147574164656608319580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50277647326174147302895696771197619095046499126943152131073243631420073986358642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19164636777180815649 : Int) * (11359454990658226406170541832254574172284215557101256555754476768 : Int) * (50277647326174147302895696771197619095046499126943152131073243631420073986358642578125 : Int) = (217699828882698804447710661877263641134713171524398493149737756713249147137461342432 : Int) * 898920025679124750625 * 55931168390858693483092563245411147034147574164656608319580078125 := rfl
  have hBridge23 : ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH2) = N3.frac (217699828882698804447710661877263641134713171524398493149737756713249147137461342432) (50277647326174147302895696771197619095046499126943152131073243631420073986358642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50277647326174147302895696771197619095046499126943152131073243631420073986358642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150832941978522441908687090313592857285139497380829456393219730894260221959075927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50277647326174147302895696771197619095046499126943152131073243631420073986358642578125 + (217699828882698804447710661877263641134713171524398493149737756713249147137461342432 : Int) * 3) * (150832941978522441908687090313592857285139497380829456393219730894260221959075927734375 : Int) = (50930746812822243716238828756829410018450638641516347610522456901559821427771026605421 : Int) * 3 * 50277647326174147302895696771197619095046499126943152131073243631420073986358642578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH2)) = N3.frac (50930746812822243716238828756829410018450638641516347610522456901559821427771026605421) (150832941978522441908687090313592857285139497380829456393219730894260221959075927734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150832941978522441908687090313592857285139497380829456393219730894260221959075927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150832941978522441908687090313592857285139497380829456393219730894260221959075927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50930746812822243716238828756829410018450638641516347610522456901559821427771026605421 : Int) * 150832941978522441908687090313592857285139497380829456393219730894260221959075927734375 = (50930746812822243716238828756829410018450638641516347610522456901559821427771026605421 : Int) * 150832941978522441908687090313592857285139497380829456393219730894260221959075927734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH2)) = q11EdgeS000G019082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 1 4 q11EdgeS000G019082F04LogH2 q11EdgeS000G019082F04LogH1 q11EdgeS000G019082F04LogH2_exact hBridge32
theorem q11EdgeS000G019082F04LogH0_exact : hsum (q11EdgeS000G019082F04LogY ^ 2) 0 6 = q11EdgeS000G019082F04LogH0 := by
  have hBridge1 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt2 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge6 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge8 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F04LogH0 = N3.frac (45520940446683208277981365784767681445923369565479113302495633520372889934675368917179413342130038526755868) (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F04LogH1 = N3.frac (50930746812822243716238828756829410018450638641516347610522456901559821427771026605421) (150832941978522441908687090313592857285139497380829456393219730894260221959075927734375) := rfl
  have hInt19 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150832941978522441908687090313592857285139497380829456393219730894260221959075927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19164636777180815649 : Int) * (50930746812822243716238828756829410018450638641516347610522456901559821427771026605421 : Int) * (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 : Int) = (325356421152765927708967648409241998938492443607704922887921668819112346557981111280361096322390821677743 : Int) * 898920025679124750625 * 150832941978522441908687090313592857285139497380829456393219730894260221959075927734375 := rfl
  have hBridge23 : ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH1) = N3.frac (325356421152765927708967648409241998938492443607704922887921668819112346557981111280361096322390821677743) (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 + (325356421152765927708967648409241998938492443607704922887921668819112346557981111280361096322390821677743 : Int) * 1) * (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 : Int) = (45520940446683208277981365784767681445923369565479113302495633520372889934675368917179413342130038526755868 : Int) * 1 * 45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH1)) = N3.frac (45520940446683208277981365784767681445923369565479113302495633520372889934675368917179413342130038526755868) (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45520940446683208277981365784767681445923369565479113302495633520372889934675368917179413342130038526755868 : Int) * 45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 = (45520940446683208277981365784767681445923369565479113302495633520372889934675368917179413342130038526755868 : Int) * 45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F04LogY ^ 2) * q11EdgeS000G019082F04LogH1)) = q11EdgeS000G019082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 0 5 q11EdgeS000G019082F04LogH1 q11EdgeS000G019082F04LogH0 q11EdgeS000G019082F04LogH1_exact hBridge32
theorem q11EdgeS000G019082F04LogP0_exact : (q11EdgeS000G019082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F04LogP0 := by
  have hBridge1 : q11EdgeS000G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082F04LogP1_exact : (q11EdgeS000G019082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F04LogP1 := by
  have hBridge1 : q11EdgeS000G019082F04LogP1 = N3.frac (19164636777180815649) (898920025679124750625) := rfl
  have hBridge2 : q11EdgeS000G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt4 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge8 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge10 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19164636777180815649 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 1 * 898920025679124750625 := rfl
  have hBridge15 : (q11EdgeS000G019082F04LogP0 * (q11EdgeS000G019082F04LogY ^ 2)) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19164636777180815649 : Int) * 898920025679124750625 = (19164636777180815649 : Int) * 898920025679124750625 := rfl
  have hBridge19 : (q11EdgeS000G019082F04LogP0 * (q11EdgeS000G019082F04LogY ^ 2)) = q11EdgeS000G019082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 0 q11EdgeS000G019082F04LogP0 q11EdgeS000G019082F04LogP1 q11EdgeS000G019082F04LogP0_exact hBridge19
theorem q11EdgeS000G019082F04LogP2_exact : (q11EdgeS000G019082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F04LogP2 := by
  have hBridge1 : q11EdgeS000G019082F04LogP2 = N3.frac (367283302801271480202397740844923291201) (808057212566958301081097958161468437890625) := rfl
  have hBridge2 : q11EdgeS000G019082F04LogP1 = N3.frac (19164636777180815649) (898920025679124750625) := rfl
  have hBridge3 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt4 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge8 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge10 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge9.trans hBridge8
  have hInt11 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (808057212566958301081097958161468437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19164636777180815649 : Int) * (19164636777180815649 : Int) * (808057212566958301081097958161468437890625 : Int) = (367283302801271480202397740844923291201 : Int) * 898920025679124750625 * 898920025679124750625 := rfl
  have hBridge15 : (q11EdgeS000G019082F04LogP1 * (q11EdgeS000G019082F04LogY ^ 2)) = N3.frac (367283302801271480202397740844923291201) (808057212566958301081097958161468437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (808057212566958301081097958161468437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (808057212566958301081097958161468437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367283302801271480202397740844923291201 : Int) * 808057212566958301081097958161468437890625 = (367283302801271480202397740844923291201 : Int) * 808057212566958301081097958161468437890625 := rfl
  have hBridge19 : (q11EdgeS000G019082F04LogP1 * (q11EdgeS000G019082F04LogY ^ 2)) = q11EdgeS000G019082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 1 q11EdgeS000G019082F04LogP1 q11EdgeS000G019082F04LogP2 q11EdgeS000G019082F04LogP1_exact hBridge19
theorem q11EdgeS000G019082F04LogP3_exact : (q11EdgeS000G019082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F04LogP3 := by
  have hBridge1 : q11EdgeS000G019082F04LogP3 = N3.frac (7038851092509685100610974568496319159161573712430724804449) (726378810270892123157046275914430480962955508631904004150390625) := rfl
  have hBridge2 : q11EdgeS000G019082F04LogP2 = N3.frac (367283302801271480202397740844923291201) (808057212566958301081097958161468437890625) := rfl
  have hBridge3 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt4 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge8 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge10 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge9.trans hBridge8
  have hInt11 : (808057212566958301081097958161468437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (726378810270892123157046275914430480962955508631904004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367283302801271480202397740844923291201 : Int) * (19164636777180815649 : Int) * (726378810270892123157046275914430480962955508631904004150390625 : Int) = (7038851092509685100610974568496319159161573712430724804449 : Int) * 808057212566958301081097958161468437890625 * 898920025679124750625 := rfl
  have hBridge15 : (q11EdgeS000G019082F04LogP2 * (q11EdgeS000G019082F04LogY ^ 2)) = N3.frac (7038851092509685100610974568496319159161573712430724804449) (726378810270892123157046275914430480962955508631904004150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (726378810270892123157046275914430480962955508631904004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (726378810270892123157046275914430480962955508631904004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7038851092509685100610974568496319159161573712430724804449 : Int) * 726378810270892123157046275914430480962955508631904004150390625 = (7038851092509685100610974568496319159161573712430724804449 : Int) * 726378810270892123157046275914430480962955508631904004150390625 := rfl
  have hBridge19 : (q11EdgeS000G019082F04LogP2 * (q11EdgeS000G019082F04LogY ^ 2)) = q11EdgeS000G019082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 2 q11EdgeS000G019082F04LogP2 q11EdgeS000G019082F04LogP3 q11EdgeS000G019082F04LogP2_exact hBridge19
theorem q11EdgeS000G019082F04LogP4_exact : (q11EdgeS000G019082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F04LogP4 := by
  have hBridge1 : q11EdgeS000G019082F04LogP4 = N3.frac (134897024516610474736364526135468867409922768957321224898783939493929844022401) (652956458781482432505138919106462585649954534116144832871081086122338623199462890625) := rfl
  have hBridge2 : q11EdgeS000G019082F04LogP3 = N3.frac (7038851092509685100610974568496319159161573712430724804449) (726378810270892123157046275914430480962955508631904004150390625) := rfl
  have hBridge3 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt4 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge8 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge10 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge9.trans hBridge8
  have hInt11 : (726378810270892123157046275914430480962955508631904004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (652956458781482432505138919106462585649954534116144832871081086122338623199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7038851092509685100610974568496319159161573712430724804449 : Int) * (19164636777180815649 : Int) * (652956458781482432505138919106462585649954534116144832871081086122338623199462890625 : Int) = (134897024516610474736364526135468867409922768957321224898783939493929844022401 : Int) * 726378810270892123157046275914430480962955508631904004150390625 * 898920025679124750625 := rfl
  have hBridge15 : (q11EdgeS000G019082F04LogP3 * (q11EdgeS000G019082F04LogY ^ 2)) = N3.frac (134897024516610474736364526135468867409922768957321224898783939493929844022401) (652956458781482432505138919106462585649954534116144832871081086122338623199462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (652956458781482432505138919106462585649954534116144832871081086122338623199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (652956458781482432505138919106462585649954534116144832871081086122338623199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134897024516610474736364526135468867409922768957321224898783939493929844022401 : Int) * 652956458781482432505138919106462585649954534116144832871081086122338623199462890625 = (134897024516610474736364526135468867409922768957321224898783939493929844022401 : Int) * 652956458781482432505138919106462585649954534116144832871081086122338623199462890625 := rfl
  have hBridge19 : (q11EdgeS000G019082F04LogP3 * (q11EdgeS000G019082F04LogY ^ 2)) = q11EdgeS000G019082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 3 q11EdgeS000G019082F04LogP3 q11EdgeS000G019082F04LogP4 q11EdgeS000G019082F04LogP3_exact hBridge19
theorem q11EdgeS000G019082F04LogP5_exact : (q11EdgeS000G019082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F04LogP5 := by
  have hBridge1 : q11EdgeS000G019082F04LogP5 = N3.frac (2585252477183295244552100811123638196196504897869172424606817879983859234339951472748956207353249) (586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625) := rfl
  have hBridge2 : q11EdgeS000G019082F04LogP4 = N3.frac (134897024516610474736364526135468867409922768957321224898783939493929844022401) (652956458781482432505138919106462585649954534116144832871081086122338623199462890625) := rfl
  have hBridge3 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt4 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge8 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge10 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge9.trans hBridge8
  have hInt11 : (652956458781482432505138919106462585649954534116144832871081086122338623199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134897024516610474736364526135468867409922768957321224898783939493929844022401 : Int) * (19164636777180815649 : Int) * (586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625 : Int) = (2585252477183295244552100811123638196196504897869172424606817879983859234339951472748956207353249 : Int) * 652956458781482432505138919106462585649954534116144832871081086122338623199462890625 * 898920025679124750625 := rfl
  have hBridge15 : (q11EdgeS000G019082F04LogP4 * (q11EdgeS000G019082F04LogY ^ 2)) = N3.frac (2585252477183295244552100811123638196196504897869172424606817879983859234339951472748956207353249) (586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2585252477183295244552100811123638196196504897869172424606817879983859234339951472748956207353249 : Int) * 586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625 = (2585252477183295244552100811123638196196504897869172424606817879983859234339951472748956207353249 : Int) * 586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625 := rfl
  have hBridge19 : (q11EdgeS000G019082F04LogP4 * (q11EdgeS000G019082F04LogY ^ 2)) = q11EdgeS000G019082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 4 q11EdgeS000G019082F04LogP4 q11EdgeS000G019082F04LogP5 q11EdgeS000G019082F04LogP4_exact hBridge19
theorem q11EdgeS000G019082F04LogP6_exact : (q11EdgeS000G019082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F04LogP6 := by
  have hBridge1 : q11EdgeS000G019082F04LogP6 = N3.frac (49545424702524787518283155319073909091346226344250631147813974836728026193616580932021780831978121946543629290193601) (527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625) := rfl
  have hBridge2 : q11EdgeS000G019082F04LogP5 = N3.frac (2585252477183295244552100811123638196196504897869172424606817879983859234339951472748956207353249) (586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625) := rfl
  have hBridge3 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hInt4 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge8 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge10 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge9.trans hBridge8
  have hInt11 : (586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2585252477183295244552100811123638196196504897869172424606817879983859234339951472748956207353249 : Int) * (19164636777180815649 : Int) * (527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625 : Int) = (49545424702524787518283155319073909091346226344250631147813974836728026193616580932021780831978121946543629290193601 : Int) * 586955636695200550003537638134525187623180222361966342592307946124075033611914127349338340854644775390625 * 898920025679124750625 := rfl
  have hBridge15 : (q11EdgeS000G019082F04LogP5 * (q11EdgeS000G019082F04LogY ^ 2)) = N3.frac (49545424702524787518283155319073909091346226344250631147813974836728026193616580932021780831978121946543629290193601) (527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49545424702524787518283155319073909091346226344250631147813974836728026193616580932021780831978121946543629290193601 : Int) * 527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625 = (49545424702524787518283155319073909091346226344250631147813974836728026193616580932021780831978121946543629290193601 : Int) * 527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625 := rfl
  have hBridge19 : (q11EdgeS000G019082F04LogP5 * (q11EdgeS000G019082F04LogY ^ 2)) = q11EdgeS000G019082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04LogY ^ 2) 5 q11EdgeS000G019082F04LogP5 q11EdgeS000G019082F04LogP6 q11EdgeS000G019082F04LogP5_exact hBridge19
def q11EdgeS000G019082F04LogPositive : QI := ⟨((4249344182183 : Rat) / 1099511627776), ((4249344182247 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F04LogPositive_exact : logPos q11EdgeS000G019082F04LogArgument q11EdgeS000G019082F04LogK = q11EdgeS000G019082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082F04LogArgument q11EdgeS000G019082F04LogK q11EdgeS000G019082F04LogDown q11EdgeS000G019082F04LogUp q11EdgeS000G019082F04LogY q11EdgeS000G019082F04LogH0 q11EdgeS000G019082F04LogP6 q11EdgeS000G019082F04LogPositive
    q11EdgeS000G019082F04LogDown_exact q11EdgeS000G019082F04LogUp_exact q11EdgeS000G019082F04LogY_exact q11EdgeS000G019082F04LogH0_exact q11EdgeS000G019082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F04LogDown = N3.frac (12802125841) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G019082F04LogUp = N3.frac (819336053825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082F04LogY = N3.frac (-4377743343) (29981995025) := rfl
  have hBridge7 : q11EdgeS000G019082F04LogH0 = N3.frac (45520940446683208277981365784767681445923369565479113302495633520372889934675368917179413342130038526755868) (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125) := rfl
  have hBridge8 : q11EdgeS000G019082F04LogP6 = N3.frac (49545424702524787518283155319073909091346226344250631147813974836728026193616580932021780831978121946543629290193601) (527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (12802125841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12802125840 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (29981995025 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29981995024 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4377743343 : Int) * 1 < (0 : Int) * 29981995025 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4377743342 rfl
  have hBridge16 : q11EdgeS000G019082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082F04LogY) = N3.frac (4377743343) (29981995025) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4377743343) (29981995025))
  have hInt18 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4377743343 : Int) * (45520940446683208277981365784767681445923369565479113302495633520372889934675368917179413342130038526755868 : Int) * (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 : Int) = (-199278994007566861468815417542314688251435645603404990865543004930380073789196801143251295095155157600839028523186724 : Int) * 29981995025 * 45195584025530442350272398136358439446984877121871408379607711851553777588117387805899052245807647705078125 := rfl
  have hBridge22 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0) = N3.frac (-199278994007566861468815417542314688251435645603404990865543004930380073789196801143251295095155157600839028523186724) (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-199278994007566861468815417542314688251435645603404990865543004930380073789196801143251295095155157600839028523186724 : Int) * (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 : Int) = (-398557988015133722937630835084629376502871291206809981731086009860760147578393602286502590190310315201678057046373448 : Int) * 1 * 1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) = N3.frac (-398557988015133722937630835084629376502871291206809981731086009860760147578393602286502590190310315201678057046373448) (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15819285384208285212581856078793942436620832046950236043643020798331103868646358567208029972478621679772585309400793017446994781494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4377743343 : Int) * (49545424702524787518283155319073909091346226344250631147813974836728026193616580932021780831978121946543629290193601 : Int) * (15819285384208285212581856078793942436620832046950236043643020798331103868646358567208029972478621679772585309400793017446994781494140625 : Int) = (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143 : Int) * 29981995025 * 527626176010556696187759976415843676387269764312497948713238464635196632271016080165200079859549695851921892225742340087890625 := rfl
  have hBridge32 : ((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) = N3.frac (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143) (15819285384208285212581856078793942436620832046950236043643020798331103868646358567208029972478621679772585309400793017446994781494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (29981995025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4377743343 : Int) * (-4377743343 : Int) * (898920025679124750625 : Int) = (19164636777180815649 : Int) * 29981995025 * 29981995025 := rfl
  have hBridge37 : (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) = N3.frac (19164636777180815649) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082F04LogY ^ 2) = (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogY) := pow_two q11EdgeS000G019082F04LogY
  have hBridge39 : (q11EdgeS000G019082F04LogY ^ 2) = N3.frac (19164636777180815649) (898920025679124750625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 898920025679124750625 - (19164636777180815649 : Int) * 1) * (898920025679124750625 : Int) = (879755388901943934976 : Int) * 1 * 898920025679124750625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2)) = N3.frac (879755388901943934976) (898920025679124750625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15819285384208285212581856078793942436620832046950236043643020798331103868646358567208029972478621679772585309400793017446994781494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (898920025679124750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15482024170972019155618613767631554535718756832627771841098879689711649810307809549041115250883500950296126364221440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (879755388901943934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143 : Int) * 898920025679124750625 * (15482024170972019155618613767631554535718756832627771841098879689711649810307809549041115250883500950296126364221440000000000000000000000 : Int) = (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143 : Int) * 15819285384208285212581856078793942436620832046950236043643020798331103868646358567208029972478621679772585309400793017446994781494140625 * (879755388901943934976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))) = N3.frac (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143) (15482024170972019155618613767631554535718756832627771841098879689711649810307809549041115250883500950296126364221440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15482024170972019155618613767631554535718756832627771841098879689711649810307809549041115250883500950296126364221440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143 : Int) * (7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000 : Int) = (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143 : Int) * 1 * 15482024170972019155618613767631554535718756832627771841098879689711649810307809549041115250883500950296126364221440000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2)))) = N3.frac (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143) (7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G019082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G019082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G019082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819336053825 : Int) * 17179869184 - (12802125841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS000G019082F04LogUp - q11EdgeS000G019082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819336053824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12802125841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (819336053824 : Int) = (1 : Int) * 1099511627776 * (12802125841 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082F04LogUp - q11EdgeS000G019082F04LogDown) / q11EdgeS000G019082F04LogDown) = N3.frac (1) (819336053824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-398557988015133722937630835084629376502871291206809981731086009860760147578393602286502590190310315201678057046373448 : Int) * 7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000 - (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143 : Int) * 1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125) * (119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 : Int) = (-35063353777963243990917526217884608597856022408051600055179068872923248351443743615753630738462832165122177235790381509642564300120293127 : Int) * 1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 * 7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) = N3.frac (-35063353777963243990917526217884608597856022408051600055179068872923248351443743615753630738462832165122177235790381509642564300120293127) (119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35063353777963243990917526217884608597856022408051600055179068872923248351443743615753630738462832165122177235790381509642564300120293127 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000) * (119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 : Int) = (460723695062359060525583837832087153033359819803309255433678527126021274171680096319448544215462395499931767819319137030789827910544589049 : Int) * 119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) + ((q11EdgeS000G019082F04LogK : Rat) * L2.lo)) = N3.frac (460723695062359060525583837832087153033359819803309255433678527126021274171680096319448544215462395499931767819319137030789827910544589049) (119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-398557988015133722937630835084629376502871291206809981731086009860760147578393602286502590190310315201678057046373448 : Int) * 7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000 + (216897153167585643850653573987110846449628121286714426830891077343855628570634616269579086568197224873123574984204851958948143 : Int) * 1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125) * (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Int) = (-175316768856414058366779441936422392595265041687015269597741322632659015846264951278890422786798981494108513548490877000645274298923451613 : Int) * 1355053775405423195531916348319118003116264337118184884727141728184918898166892020312461050086019970600605010986328125 * 7741012085486009577809306883815777267859378416313885920549439844855824905153904774520557625441750475148063182110720000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) = N3.frac (-175316768856414058366779441936422392595265041687015269597741322632659015846264951278890422786798981494108513548490877000645274298923451613) (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819336053824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-175316768856414058366779441936422392595265041687015269597741322632659015846264951278890422786798981494108513548490877000645274298923451613 : Int) * 819336053824 + (1 : Int) * 596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000) * (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Int) = (-175316768855686569410568489215691218340235247137646621921039607261810940395501057765385528339648308005184354328424317000645274298923451613 : Int) * 596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 * 819336053824 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) + ((q11EdgeS000G019082F04LogUp - q11EdgeS000G019082F04LogDown) / q11EdgeS000G019082F04LogDown)) = N3.frac (-175316768855686569410568489215691218340235247137646621921039607261810940395501057765385528339648308005184354328424317000645274298923451613) (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-175316768855686569410568489215691218340235247137646621921039607261810940395501057765385528339648308005184354328424317000645274298923451613 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000) * (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Int) = (2303618475345924953175514678617662126240791863699480544620999405561248687515411983118948737536158934325913868570077364421035091944536111907 : Int) * 596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) + ((q11EdgeS000G019082F04LogUp - q11EdgeS000G019082F04LogDown) / q11EdgeS000G019082F04LogDown)) + ((q11EdgeS000G019082F04LogK : Rat) * L2.hi)) = N3.frac (2303618475345924953175514678617662126240791863699480544620999405561248687515411983118948737536158934325913868570077364421035091944536111907) (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249344182183 : Int) * 119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 ≤ (460723695062359060525583837832087153033359819803309255433678527126021274171680096319448544215462395499931767819319137030789827910544589049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96558001102199947528272303251426886472609997158119569842325161429598187091918771436513398047502922243451074728876012865798019894973825024 rfl
  have hInt115 : (460723695062359060525583837832087153033359819803309255433678527126021274171680096319448544215462395499931767819319137030789827910544589049 : Int) * 1099511627776 < ((4249344182183 : Int)+1) * 119211586116484547498263326010762969925034427611233843176461373610779703539370133527616587431802957317280173004505088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22653585014284599969991022759336083452424430453114273334136212181181516447451362091103189384300035073829098275629075134201980105026174975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) + ((q11EdgeS000G019082F04LogK : Rat) * L2.lo))) = N3.frac (4249344182183) 1099511627776 := root129_rdn_cert (4249344182183 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249344182247 : Int)-1) * 596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 < (2303618475345924953175514678617662126240791863699480544620999405561248687515411983118948737536158934325913868570077364421035091944536111907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457088007831133651598816813429707182156786223077743790054113142418739042242884949182806765319245326768698274292903518754725512079665528831 rfl
  have hInt119 : (2303618475345924953175514678617662126240791863699480544620999405561248687515411983118948737536158934325913868570077364421035091944536111907 : Int) * 1099511627776 ≤ (4249344182247 : Int) * 596057930582422737491316630053814849625172138056169215882306868053898517696850667638082937159014786586400865022525440000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138969922751289085892499816624107667468385914978425425828193725635159475453965718455276171839769459817702590729621921245274487920334471168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) + ((q11EdgeS000G019082F04LogUp - q11EdgeS000G019082F04LogDown) / q11EdgeS000G019082F04LogDown)) + ((q11EdgeS000G019082F04LogK : Rat) * L2.hi))) = N3.frac (4249344182247) 1099511627776 := root129_rup_cert (4249344182247 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082F04LogPositive.lo = N3.frac (4249344182183) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G019082F04LogPositive.hi = N3.frac (4249344182247) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249344182183 : Int) * 1099511627776 = (4249344182183 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) + ((q11EdgeS000G019082F04LogK : Rat) * L2.lo))) = q11EdgeS000G019082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249344182247 : Int) * 1099511627776 = (4249344182247 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082F04LogY * q11EdgeS000G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F04LogY) * q11EdgeS000G019082F04LogP6) / ((1 : Rat) - (q11EdgeS000G019082F04LogY ^ 2))))) + ((q11EdgeS000G019082F04LogUp - q11EdgeS000G019082F04LogDown) / q11EdgeS000G019082F04LogDown)) + ((q11EdgeS000G019082F04LogK : Rat) * L2.hi))) = q11EdgeS000G019082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082F04LogValue : QI := ⟨((4249344182183 : Rat) / 1099511627776), ((4249344182247 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F04LogValue_exact : logI q11EdgeS000G019082F04LogArgument = q11EdgeS000G019082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082F04LogArgument q11EdgeS000G019082F04LogK q11EdgeS000G019082F04LogPositive q11EdgeS000G019082F04LogValue q11EdgeS000G019082F04LogK_exact q11EdgeS000G019082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F04LogArgument = N3.frac (4659470426885056403620206286546906672774601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (4659470426885056403620206286546906672774601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4659470426885056403620206286546906672774600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F04LogPositive.lo = N3.frac (4249344182183) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082F04LogPositive.hi = N3.frac (4249344182247) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082F04LogValue.lo = N3.frac (4249344182183) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082F04LogValue.hi = N3.frac (4249344182247) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249344182183 : Int) * 1099511627776 = (4249344182183 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082F04LogPositive.lo = q11EdgeS000G019082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249344182247 : Int) * 1099511627776 = (4249344182247 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082F04LogPositive.hi = q11EdgeS000G019082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082F04AtanMagnitude : Rat := ((2158554111716531742301 : Rat) / 10703909412500000000)
def q11EdgeS000G019082F04AtanReduced : Rat := ((10703909412500000000 : Rat) / 2158554111716531742301)
def q11EdgeS000G019082F04AtanRatio : Rat := ((10703909412500000000 : Rat) / 2158554111716531742301)
def q11EdgeS000G019082F04AtanDown : Rat := ((5452294569 : Rat) / 1099511627776)
def q11EdgeS000G019082F04AtanUp : Rat := ((2726147285 : Rat) / 549755813888)
def q11EdgeS000G019082F04AtanIndex : Nat := 0
theorem q11EdgeS000G019082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082F04AtanArgument = q11EdgeS000G019082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082F04AtanArgument = N3.frac (2158554111716531742301) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (2158554111716531742301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158554111716531742301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082F04AtanMagnitude = N3.frac (2158554111716531742301) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2158554111716531742301 : Int) * 10703909412500000000 = (2158554111716531742301 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082F04AtanArgument = q11EdgeS000G019082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082F04AtanMagnitude = q11EdgeS000G019082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G019082F04AtanMagnitude = N3.frac (2158554111716531742301) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (2158554111716531742301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147850202304031742300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (2158554111716531742301 : Int) = (10703909412500000000 : Int) * 1 * (2158554111716531742301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082F04AtanMagnitude) = N3.frac (10703909412500000000) (2158554111716531742301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082F04AtanReduced = N3.frac (10703909412500000000) (2158554111716531742301) := rfl
  have hInt14 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 2158554111716531742301 = (10703909412500000000 : Int) * 2158554111716531742301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082F04AtanMagnitude) = q11EdgeS000G019082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082F04AtanIndex_exact : atIdx q11EdgeS000G019082F04AtanReduced = q11EdgeS000G019082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G019082F04AtanReduced = N3.frac (10703909412500000000) (2158554111716531742301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2158554111716531742301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2158554111716531742300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 2158554111716531742301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2072922836416531742300 rfl
  have hBridge13 : q11EdgeS000G019082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082F04AtanIndex]
theorem q11EdgeS000G019082F04AtanRatio_exact : (q11EdgeS000G019082F04AtanReduced - (q11EdgeS000G019082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082F04AtanReduced * ((q11EdgeS000G019082F04AtanIndex : Rat) / 4)) = q11EdgeS000G019082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G019082F04AtanReduced = N3.frac (10703909412500000000) (2158554111716531742301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 2158554111716531742301) * (2158554111716531742301 : Int) = (10703909412500000000 : Int) * 2158554111716531742301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082F04AtanReduced - ((q11EdgeS000G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (2158554111716531742301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2158554111716531742301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082F04AtanReduced * ((q11EdgeS000G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082F04AtanReduced * ((q11EdgeS000G019082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (2158554111716531742301 : Int) = (10703909412500000000 : Int) * 2158554111716531742301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F04AtanReduced - ((q11EdgeS000G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F04AtanReduced * ((q11EdgeS000G019082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (2158554111716531742301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082F04AtanRatio = N3.frac (10703909412500000000) (2158554111716531742301) := rfl
  have hInt35 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2158554111716531742301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 2158554111716531742301 = (10703909412500000000 : Int) * 2158554111716531742301 := rfl
  have hBridge38 : ((q11EdgeS000G019082F04AtanReduced - ((q11EdgeS000G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F04AtanReduced * ((q11EdgeS000G019082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082F04AtanDown_exact : rdn q11EdgeS000G019082F04AtanRatio = q11EdgeS000G019082F04AtanDown := by
  have hBridge1 : q11EdgeS000G019082F04AtanRatio = N3.frac (10703909412500000000) (2158554111716531742301) := rfl
  have hInt2 : 0 < (2158554111716531742301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5452294569 : Int) * 2158554111716531742301 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1500057555536150136731 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((5452294569 : Int)+1) * 2158554111716531742301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658496556180381605569 rfl
  have hBridge5 : (rdn q11EdgeS000G019082F04AtanRatio) = N3.frac (5452294569) 1099511627776 := root129_rdn_cert (5452294569 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5452294569 : Int) * 1099511627776 = (5452294569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082F04AtanRatio) = q11EdgeS000G019082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082F04AtanUp_exact : rup q11EdgeS000G019082F04AtanRatio = q11EdgeS000G019082F04AtanUp := by
  have hBridge1 : q11EdgeS000G019082F04AtanRatio = N3.frac (10703909412500000000) (2158554111716531742301) := rfl
  have hInt2 : 0 < (2158554111716531742301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5452294570 : Int)-1) * 2158554111716531742301 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1500057555536150136730 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (5452294570 : Int) * 2158554111716531742301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658496556180381605570 rfl
  have hBridge5 : (rup q11EdgeS000G019082F04AtanRatio) = N3.frac (5452294570) 1099511627776 := root129_rup_cert (5452294570 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F04AtanUp = N3.frac (2726147285) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5452294570 : Int) * 549755813888 = (2726147285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082F04AtanRatio) = q11EdgeS000G019082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082F04AtanH0 : Rat := ((994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G019082F04AtanH1 : Rat := ((822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G019082F04AtanH2 : Rat := ((136044834458899339283404440040838202635581437993752614989456745603565404877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G019082F04AtanH3 : Rat := ((16076210544175681151827476111077853725758682041575 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G019082F04AtanH4 : Rat := ((13297916468116316599706087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G019082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F04AtanP1 : Rat := ((29727516067146895761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082F04AtanP2 : Rat := ((883725211522476840679624962338599769121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082F04AtanP3 : Rat := ((26270955424477219300400430471571503796864342919866453596081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082F04AtanP4 : Rat := ((780970249480446433817411955533654474699485343285882469838786600452794505112641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082F04AtanP5 : Rat := ((23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082F04AtanP6 : Rat := ((690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082F04AtanH6_exact : hsum (-q11EdgeS000G019082F04AtanDown ^ 2) 6 0 = q11EdgeS000G019082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge8 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (-29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082F04AtanH5_exact : hsum (-q11EdgeS000G019082F04AtanDown ^ 2) 5 1 = q11EdgeS000G019082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge8 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (-29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-29727516067146895761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH6)) = q11EdgeS000G019082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F04AtanDown ^ 2) 5 0 q11EdgeS000G019082F04AtanH6 q11EdgeS000G019082F04AtanH5 q11EdgeS000G019082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ceca795cec67390e : q11EdgeS000G019082F04AtanH4 = N3.frac (13297916468116316599706087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanH4_exact : hsum (-q11EdgeS000G019082F04AtanDown ^ 2) 4 2 = q11EdgeS000G019082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge8 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (-29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F04AtanH4 = N3.frac (13297916468116316599706087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ceca795cec67390e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-29727516067146895761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-29727516067146895761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH5) = N3.frac (-29727516067146895761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-29727516067146895761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297916468116316599706087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH5)) = N3.frac (13297916468116316599706087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297916468116316599706087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297916468116316599706087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH5)) = q11EdgeS000G019082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F04AtanDown ^ 2) 4 1 q11EdgeS000G019082F04AtanH5 q11EdgeS000G019082F04AtanH4 q11EdgeS000G019082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_042329c5880d7e03 : q11EdgeS000G019082F04AtanH3 = N3.frac (16076210544175681151827476111077853725758682041575) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanH3_exact : hsum (-q11EdgeS000G019082F04AtanDown ^ 2) 3 3 = q11EdgeS000G019082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge8 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (-29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F04AtanH3 = N3.frac (16076210544175681151827476111077853725758682041575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_042329c5880d7e03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F04AtanH4 = N3.frac (13297916468116316599706087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ceca795cec67390e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-29727516067146895761 : Int) * (13297916468116316599706087 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-43923780607278344722435543037070065225133023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH4) = N3.frac (-43923780607278344722435543037070065225133023) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-43923780607278344722435543037070065225133023 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076210544175681151827476111077853725758682041575 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH4)) = N3.frac (16076210544175681151827476111077853725758682041575) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076210544175681151827476111077853725758682041575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076210544175681151827476111077853725758682041575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH4)) = q11EdgeS000G019082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F04AtanDown ^ 2) 3 2 q11EdgeS000G019082F04AtanH4 q11EdgeS000G019082F04AtanH3 q11EdgeS000G019082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_68cc9d045594c82a : q11EdgeS000G019082F04AtanH2 = N3.frac (136044834458899339283404440040838202635581437993752614989456745603565404877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanH2_exact : hsum (-q11EdgeS000G019082F04AtanDown ^ 2) 2 4 = q11EdgeS000G019082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge8 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (-29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F04AtanH2 = N3.frac (136044834458899339283404440040838202635581437993752614989456745603565404877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68cc9d045594c82a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F04AtanH3 = N3.frac (16076210544175681151827476111077853725758682041575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_042329c5880d7e03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-29727516067146895761 : Int) * (16076210544175681151827476111077853725758682041575 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-477905807250818901893503273304616626964413134008957181386379193263575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH3) = N3.frac (-477905807250818901893503273304616626964413134008957181386379193263575) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-477905807250818901893503273304616626964413134008957181386379193263575 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136044834458899339283404440040838202635581437993752614989456745603565404877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH3)) = N3.frac (136044834458899339283404440040838202635581437993752614989456745603565404877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136044834458899339283404440040838202635581437993752614989456745603565404877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136044834458899339283404440040838202635581437993752614989456745603565404877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH3)) = q11EdgeS000G019082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F04AtanDown ^ 2) 2 3 q11EdgeS000G019082F04AtanH3 q11EdgeS000G019082F04AtanH2 q11EdgeS000G019082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ebc9991160fcd011 : q11EdgeS000G019082F04AtanH1 = N3.frac (822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanH1_exact : hsum (-q11EdgeS000G019082F04AtanDown ^ 2) 1 5 = q11EdgeS000G019082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge8 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (-29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F04AtanH1 = N3.frac (822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebc9991160fcd011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F04AtanH2 = N3.frac (136044834458899339283404440040838202635581437993752614989456745603565404877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68cc9d045594c82a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-29727516067146895761 : Int) * (136044834458899339283404440040838202635581437993752614989456745603565404877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-4044275002229269769171048799439588694887226742700271048733907044156138441588396803221680026397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH2) = N3.frac (-4044275002229269769171048799439588694887226742700271048733907044156138441588396803221680026397) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-4044275002229269769171048799439588694887226742700271048733907044156138441588396803221680026397 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH2)) = N3.frac (822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH2)) = q11EdgeS000G019082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F04AtanDown ^ 2) 1 4 q11EdgeS000G019082F04AtanH2 q11EdgeS000G019082F04AtanH1 q11EdgeS000G019082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a4bf1aab29fa65f7 : q11EdgeS000G019082F04AtanH0 = N3.frac (994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanH0_exact : hsum (-q11EdgeS000G019082F04AtanDown ^ 2) 0 6 = q11EdgeS000G019082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge8 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (-29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F04AtanH0 = N3.frac (994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4bf1aab29fa65f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F04AtanH1 = N3.frac (822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebc9991160fcd011
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-29727516067146895761 : Int) * (822342876004543693912775843728879245355956579427083215616464817290422126010221846568430738430502569 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-8148737019709620036123063358798269077803001714498882301600793832903183613215590355436314341199978118243272247828570003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH1) = N3.frac (-8148737019709620036123063358798269077803001714498882301600793832903183613215590355436314341199978118243272247828570003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-8148737019709620036123063358798269077803001714498882301600793832903183613215590355436314341199978118243272247828570003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH1)) = N3.frac (994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F04AtanDown ^ 2)) * q11EdgeS000G019082F04AtanH1)) = q11EdgeS000G019082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F04AtanDown ^ 2) 0 5 q11EdgeS000G019082F04AtanH1 q11EdgeS000G019082F04AtanH0 q11EdgeS000G019082F04AtanH1_exact hBridge33
theorem q11EdgeS000G019082F04AtanP0_exact : (q11EdgeS000G019082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35c126ac13754bd6 : q11EdgeS000G019082F04AtanP1 = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanP1_exact : (q11EdgeS000G019082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G019082F04AtanP1 = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35c126ac13754bd6
  have hBridge2 : q11EdgeS000G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge10 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (29727516067146895761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F04AtanP0 * (q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29727516067146895761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (29727516067146895761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F04AtanP0 * (q11EdgeS000G019082F04AtanDown ^ 2)) = q11EdgeS000G019082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04AtanDown ^ 2) 0 q11EdgeS000G019082F04AtanP0 q11EdgeS000G019082F04AtanP1 q11EdgeS000G019082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9197ad32fec992cd : q11EdgeS000G019082F04AtanP2 = N3.frac (883725211522476840679624962338599769121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanP2_exact : (q11EdgeS000G019082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G019082F04AtanP2 = N3.frac (883725211522476840679624962338599769121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9197ad32fec992cd
  have hBridge2 : q11EdgeS000G019082F04AtanP1 = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35c126ac13754bd6
  have hBridge3 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge10 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29727516067146895761 : Int) * (29727516067146895761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (883725211522476840679624962338599769121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F04AtanP1 * (q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (883725211522476840679624962338599769121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (883725211522476840679624962338599769121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (883725211522476840679624962338599769121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F04AtanP1 * (q11EdgeS000G019082F04AtanDown ^ 2)) = q11EdgeS000G019082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04AtanDown ^ 2) 1 q11EdgeS000G019082F04AtanP1 q11EdgeS000G019082F04AtanP2 q11EdgeS000G019082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5c71cc1741425c07 : q11EdgeS000G019082F04AtanP3 = N3.frac (26270955424477219300400430471571503796864342919866453596081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanP3_exact : (q11EdgeS000G019082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G019082F04AtanP3 = N3.frac (26270955424477219300400430471571503796864342919866453596081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c71cc1741425c07
  have hBridge2 : q11EdgeS000G019082F04AtanP2 = N3.frac (883725211522476840679624962338599769121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9197ad32fec992cd
  have hBridge3 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge10 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (883725211522476840679624962338599769121 : Int) * (29727516067146895761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (26270955424477219300400430471571503796864342919866453596081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F04AtanP2 * (q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (26270955424477219300400430471571503796864342919866453596081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26270955424477219300400430471571503796864342919866453596081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (26270955424477219300400430471571503796864342919866453596081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F04AtanP2 * (q11EdgeS000G019082F04AtanDown ^ 2)) = q11EdgeS000G019082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04AtanDown ^ 2) 2 q11EdgeS000G019082F04AtanP2 q11EdgeS000G019082F04AtanP3 q11EdgeS000G019082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c937fec8f20b93a9 : q11EdgeS000G019082F04AtanP4 = N3.frac (780970249480446433817411955533654474699485343285882469838786600452794505112641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanP4_exact : (q11EdgeS000G019082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G019082F04AtanP4 = N3.frac (780970249480446433817411955533654474699485343285882469838786600452794505112641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c937fec8f20b93a9
  have hBridge2 : q11EdgeS000G019082F04AtanP3 = N3.frac (26270955424477219300400430471571503796864342919866453596081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c71cc1741425c07
  have hBridge3 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge10 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26270955424477219300400430471571503796864342919866453596081 : Int) * (29727516067146895761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (780970249480446433817411955533654474699485343285882469838786600452794505112641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F04AtanP3 * (q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (780970249480446433817411955533654474699485343285882469838786600452794505112641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (780970249480446433817411955533654474699485343285882469838786600452794505112641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (780970249480446433817411955533654474699485343285882469838786600452794505112641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F04AtanP3 * (q11EdgeS000G019082F04AtanDown ^ 2)) = q11EdgeS000G019082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04AtanDown ^ 2) 3 q11EdgeS000G019082F04AtanP3 q11EdgeS000G019082F04AtanP4 q11EdgeS000G019082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5fbfed1e5d3b710 : q11EdgeS000G019082F04AtanP5 = N3.frac (23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanP5_exact : (q11EdgeS000G019082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G019082F04AtanP5 = N3.frac (23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5fbfed1e5d3b710
  have hBridge2 : q11EdgeS000G019082F04AtanP4 = N3.frac (780970249480446433817411955533654474699485343285882469838786600452794505112641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c937fec8f20b93a9
  have hBridge3 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge10 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (780970249480446433817411955533654474699485343285882469838786600452794505112641 : Int) * (29727516067146895761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F04AtanP4 * (q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F04AtanP4 * (q11EdgeS000G019082F04AtanDown ^ 2)) = q11EdgeS000G019082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04AtanDown ^ 2) 4 q11EdgeS000G019082F04AtanP4 q11EdgeS000G019082F04AtanP5 q11EdgeS000G019082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_237604408ab9c405 : q11EdgeS000G019082F04AtanP6 = N3.frac (690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanP6_exact : (q11EdgeS000G019082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G019082F04AtanP6 = N3.frac (690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_237604408ab9c405
  have hBridge2 : q11EdgeS000G019082F04AtanP5 = N3.frac (23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5fbfed1e5d3b710
  have hBridge3 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5452294569 : Int) * (5452294569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29727516067146895761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F04AtanDown ^ 2) = (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanDown) := pow_two q11EdgeS000G019082F04AtanDown
  have hBridge10 : (q11EdgeS000G019082F04AtanDown ^ 2) = N3.frac (29727516067146895761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23216305639393690982755756085999947820114009874334117842216497510708286230775465165708086790414801 : Int) * (29727516067146895761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F04AtanP5 * (q11EdgeS000G019082F04AtanDown ^ 2)) = N3.frac (690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F04AtanP5 * (q11EdgeS000G019082F04AtanDown ^ 2)) = q11EdgeS000G019082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F04AtanDown ^ 2) 5 q11EdgeS000G019082F04AtanP5 q11EdgeS000G019082F04AtanP6 q11EdgeS000G019082F04AtanP5_exact hBridge19
def q11EdgeS000G019082F04AtanSeries : QI := ⟨((85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Rat) / (5005 * 2 ^ 520)), ((85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G019082F04AtanShifted : QI := ⟨((85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Rat) / (5005 * 2 ^ 520)), ((85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G019082F04AtanPositive : QI := ⟨((513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G019082F04AtanValue : QI := ⟨((860828288149 : Rat) / 549755813888), ((430414144075 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7a5a40bf68bd4c33 : q11EdgeS000G019082F04AtanSeries.lo = N3.frac (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28d81460a648f2f6 : q11EdgeS000G019082F04AtanSeries.hi = N3.frac (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanSeries_exact : atser q11EdgeS000G019082F04AtanRatio = q11EdgeS000G019082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082F04AtanRatio q11EdgeS000G019082F04AtanDown q11EdgeS000G019082F04AtanUp q11EdgeS000G019082F04AtanH0 q11EdgeS000G019082F04AtanP6 q11EdgeS000G019082F04AtanSeries
    q11EdgeS000G019082F04AtanDown_exact q11EdgeS000G019082F04AtanUp_exact q11EdgeS000G019082F04AtanH0_exact q11EdgeS000G019082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F04AtanDown = N3.frac (5452294569) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082F04AtanUp = N3.frac (2726147285) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082F04AtanH0 = N3.frac (994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4bf1aab29fa65f7
  have hBridge7 : q11EdgeS000G019082F04AtanP6 = N3.frac (690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_237604408ab9c405
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5452294569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5452294569 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5452294569 : Int) * (994158054326440097397492758157800773347858927237536553557502251474316431292870644342058024698511865124704477937259956379757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (5420442560331656296144180799520607601508531176755386723900547154918687721325580262565733546346564104601486732787302782910525992639733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanH0) = N3.frac (5420442560331656296144180799520607601508531176755386723900547154918687721325580262565733546346564104601486732787302782910525992639733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5452294569 : Int) * (690163098914869033712812086798807227250984198092060077668014125250742153804002609937861551069532138835039696698558561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3762972515937750225858643246570693240818489943162159323491031600119907208404926120626027962370326221941240925208958072268755209 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanP6) = N3.frac (3762972515937750225858643246570693240818489943162159323491031600119907208404926120626027962370326221941240925208958072268755209) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3762972515937750225858643246570693240818489943162159323491031600119907208404926120626027962370326221941240925208958072268755209 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3762972515937750225858643246570693240818489943162159323491031600119907208404926120626027962370326221941240925208958072268755209 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanP6) / (13 : Rat)) = N3.frac (3762972515937750225858643246570693240818489943162159323491031600119907208404926120626027962370326221941240925208958072268755209) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5420442560331656296144180799520607601508531176755386723900547154918687721325580262565733546346564104601486732787302782910525992639733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3762972515937750225858643246570693240818489943162159323491031600119907208404926120626027962370326221941240925208958072268755209 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanH0) - ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanP6) / (13 : Rat))) = N3.frac (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5420442560331656296144180799520607601508531176755386723900547154918687721325580262565733546346564104601486732787302782910525992639733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3762972515937750225858643246570693240818489943162159323491031600119907208404926120626027962370326221941240925208958072268755209 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (85187868543998566278939341869192518296968288448336558643450160974915273547399359005910591689034300030428584038387039328105720095386536290989765955559145938569 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanH0) + ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanP6) / (13 : Rat))) = N3.frac (85187868543998566278939341869192518296968288448336558643450160974915273547399359005910591689034300030428584038387039328105720095386536290989765955559145938569) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2726147285 : Int) * 1099511627776 - (5452294569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082F04AtanUp - q11EdgeS000G019082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((85187868543998566278939341869192518296968288448336558643450160974915273547399359005910591689034300030428584038387039328105720095386536290989765955559145938569 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanH0) + ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F04AtanUp - q11EdgeS000G019082F04AtanDown)) = N3.frac (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082F04AtanSeries.lo = N3.frac (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a5a40bf68bd4c33
  have hBridge52 : q11EdgeS000G019082F04AtanSeries.hi = N3.frac (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28d81460a648f2f6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanH0) - ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanP6) / (13 : Rat))) = q11EdgeS000G019082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanH0) + ((q11EdgeS000G019082F04AtanDown * q11EdgeS000G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F04AtanUp - q11EdgeS000G019082F04AtanDown)) = q11EdgeS000G019082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6707fba059e6ba92 : q11EdgeS000G019082F04AtanShifted.lo = N3.frac (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f914b55c15ac8d5e : q11EdgeS000G019082F04AtanShifted.hi = N3.frac (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanShifted_exact : atanS q11EdgeS000G019082F04AtanReduced = q11EdgeS000G019082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082F04AtanReduced q11EdgeS000G019082F04AtanRatio q11EdgeS000G019082F04AtanIndex q11EdgeS000G019082F04AtanSeries q11EdgeS000G019082F04AtanShifted
    q11EdgeS000G019082F04AtanIndex_exact q11EdgeS000G019082F04AtanRatio_exact q11EdgeS000G019082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F04AtanSeries.lo = N3.frac (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a5a40bf68bd4c33
  have hBridge5 : q11EdgeS000G019082F04AtanSeries.hi = N3.frac (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28d81460a648f2f6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082F04AtanSeries.lo) = N3.frac (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082F04AtanSeries.hi) = N3.frac (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082F04AtanShifted.lo = N3.frac (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6707fba059e6ba92
  have hBridge17 : q11EdgeS000G019082F04AtanShifted.hi = N3.frac (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f914b55c15ac8d5e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082F04AtanSeries.lo) = q11EdgeS000G019082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082F04AtanSeries.hi) = q11EdgeS000G019082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_57ffaa48b4827a61 : q11EdgeS000G019082F04AtanPositive.lo = N3.frac (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48790f31c2202b68 : q11EdgeS000G019082F04AtanPositive.hi = N3.frac (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F04AtanPositive_exact : atanP q11EdgeS000G019082F04AtanMagnitude = q11EdgeS000G019082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082F04AtanMagnitude q11EdgeS000G019082F04AtanReduced q11EdgeS000G019082F04AtanShifted q11EdgeS000G019082F04AtanPositive
    q11EdgeS000G019082F04AtanReduced_exact q11EdgeS000G019082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F04AtanMagnitude = N3.frac (2158554111716531742301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (2158554111716531742301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147850202304031742300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082F04AtanShifted.lo = N3.frac (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6707fba059e6ba92
  have hBridge24 : q11EdgeS000G019082F04AtanShifted.hi = N3.frac (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f914b55c15ac8d5e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (85187868559622917773270882987257412432083085808608292347488341584965354130324344558703518617736432076261361354041973118368360242978253409264603823517128269449 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F04AtanShifted.hi) = N3.frac (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (85187868543998566278939341866295029459696220774425403343590727179485036291164496326822497356941971479956790925504997797080568904491780778578868239912204427639 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F04AtanShifted.lo) = N3.frac (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082F04AtanPositive.lo = N3.frac (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57ffaa48b4827a61
  have hBridge46 : q11EdgeS000G019082F04AtanPositive.hi = N3.frac (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48790f31c2202b68
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F04AtanShifted.hi) = q11EdgeS000G019082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F04AtanShifted.lo) = q11EdgeS000G019082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082F04AtanValue_exact : atanI q11EdgeS000G019082F04AtanArgument = q11EdgeS000G019082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082F04AtanArgument q11EdgeS000G019082F04AtanMagnitude q11EdgeS000G019082F04AtanPositive q11EdgeS000G019082F04AtanValue
    q11EdgeS000G019082F04AtanMagnitude_exact q11EdgeS000G019082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F04AtanArgument = N3.frac (2158554111716531742301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (2158554111716531742301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158554111716531742301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F04AtanPositive.lo = N3.frac (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57ffaa48b4827a61
  have hBridge10 : q11EdgeS000G019082F04AtanPositive.hi = N3.frac (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48790f31c2202b68
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721656576298 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 277063860513798098605414179271354204081429447591284621692925559259020142722824826076387903733060531184119106036100082601706700596404072656182808556135151608901416527748661248 rfl
  have hInt13 : (513072347652828076740845399586233698128262883611758260922982951981154492406825718561445626650055658353251529572357326730468940429925359378502339286064205767900567440309624923 : Int) * 1099511627776 < ((1721656576298 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50602539336605702582906109381088471055456421217626163734351906687402850297283096867427432508762474946684651045068680506315946783839055188455377055561385991098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G019082F04AtanPositive.lo) = N3.frac (1721656576298) 1099511627776 := root129_rdn_cert (1721656576298 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721656576300 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 277063862315163182001274756049321735223677855476819460890554108376437221368354145424612557051594640602784996847652993922241650127372052046446872986912874687319828135344603135 rfl
  have hInt17 : (513072347653126087597096683648492354382670726224648291242864036873399278226341100799164974228925623562229955512533592932259582432694302723894093902962768739921953253622013861 : Int) * 1099511627776 ≤ (1721656576300 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50602537535240619187045532603120939913208013332091324536723357569985771651753777519202779190228365528018760233515769185780997252871075798191312624783662912680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G019082F04AtanPositive.hi) = N3.frac (1721656576300) 1099511627776 := root129_rup_cert (1721656576300 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082F04AtanValue.lo = N3.frac (860828288149) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G019082F04AtanValue.hi = N3.frac (430414144075) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721656576298 : Int) * 549755813888 = (860828288149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082F04AtanPositive.lo) = q11EdgeS000G019082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721656576300 : Int) * 274877906944 = (430414144075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082F04AtanPositive.hi) = q11EdgeS000G019082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082F04 : EV := ⟨⟨((3569269929191 : Rat) / 549755813888), ((7138539858605 : Rat) / 1099511627776)⟩, ⟨((4249344182183 : Rat) / 2199023255552), ((4249344182247 : Rat) / 2199023255552)⟩, ⟨((860828288149 : Rat) / 549755813888), ((430414144075 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G019082F04AtU_exact : edge q11EdgeS000G019082F04U q11EdgeS000G019082Y = q11EdgeS000G019082F04 := by
  refine q11Edge082_exact q11EdgeS000G019082F04U q11EdgeS000G019082Y q11EdgeS000G019082F04LogArgument q11EdgeS000G019082F04AtanArgument q11EdgeS000G019082F04LogValue q11EdgeS000G019082F04AtanValue q11EdgeS000G019082F04
    q11EdgeS000G019082F04LogArgument_exact q11EdgeS000G019082F04AtanArgument_exact q11EdgeS000G019082F04LogValue_exact q11EdgeS000G019082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F04U = N3.frac (2158554111716531742301) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (2158554111716531742301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158554111716531742301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082F04LogValue.lo = N3.frac (4249344182183) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082F04LogValue.hi = N3.frac (4249344182247) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249344182183 : Int) * (2199023255552 : Int) = (4249344182183 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.lo) = N3.frac (4249344182183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249344182247 : Int) * (2199023255552 : Int) = (4249344182247 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.hi) = N3.frac (4249344182247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082F04AtanValue.lo = N3.frac (860828288149) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G019082F04AtanValue.hi = N3.frac (430414144075) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249344182183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050320926631 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050320926631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2158554111716531742301 : Int) * (2050320926631 : Int) * (687348509770441661440317194240000 : Int) = (4425728666517794455876111220117931 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.lo) - (1 : Rat))) = N3.frac (4425728666517794455876111220117931) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (860828288149 : Int) * (1073982046516315096000495616 : Int) = (57588925100402145640390625 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082F04AtanValue.lo) = N3.frac (57588925100402145640390625) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4425728666517794455876111220117931 : Int) * 1073982046516315096000495616 + (57588925100402145640390625 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (4462585578582051829085961220117931 : Int) * 687348509770441661440317194240000 * 1073982046516315096000495616 := rfl
  have hBridge57 : ((q11EdgeS000G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F04AtanValue.lo)) = N3.frac (4462585578582051829085961220117931) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249344182247 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050320926695 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050320926695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2158554111716531742301 : Int) * (2050320926695 : Int) * (137469701954088332288063438848000 : Int) = (885145733331188383805193850325039 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.hi) - (1 : Rat))) = N3.frac (885145733331188383805193850325039) (137469701954088332288063438848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (430414144075 : Int) * (536991023258157548000247808 : Int) = (28794462550234522537109375 : Int) * 62513982790773449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082F04AtanValue.hi) = N3.frac (28794462550234522537109375) (536991023258157548000247808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10574592458006794791389495296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((885145733331188383805193850325039 : Int) * 536991023258157548000247808 + (28794462550234522537109375 : Int) * 137469701954088332288063438848000) * (10574592458006794791389495296000 : Int) = (68655162749542186274976450025003 : Int) * 137469701954088332288063438848000 * 536991023258157548000247808 := rfl
  have hBridge77 : ((q11EdgeS000G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F04AtanValue.hi)) = N3.frac (68655162749542186274976450025003) (10574592458006794791389495296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7138539858382 : Int) * 687348509770441661440317194240000 ≤ (4462585578582051829085961220117931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 687207388548669446308166375571456 rfl
  have hInt80 : (4462585578582051829085961220117931 : Int) * 1099511627776 < ((7138539858382 : Int)+1) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141121221772215132150818668543 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F04AtanValue.lo))) = N3.frac (7138539858382) 1099511627776 := root129_rdn_cert (7138539858382 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10574592458006794791389495296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7138539858605 : Int)-1) * 10574592458006794791389495296000 < (68655162749542186274976450025003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579332184351076058201302499327 rfl
  have hInt84 : (68655162749542186274976450025003 : Int) * 1099511627776 ≤ (7138539858605 : Int) * 10574592458006794791389495296000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9995260273655718733188192796672 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F04AtanValue.hi))) = N3.frac (7138539858605) 1099511627776 := root129_rup_cert (7138539858605 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082F04.g.lo = N3.frac (3569269929191) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7138539858382 : Int) * 549755813888 = (3569269929191 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F04AtanValue.lo))) = q11EdgeS000G019082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082F04.g.hi = N3.frac (7138539858605) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7138539858605 : Int) * 1099511627776 = (7138539858605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F04AtanValue.hi))) = q11EdgeS000G019082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082F04.l.lo = N3.frac (4249344182183) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249344182183 : Int) * 2199023255552 = (4249344182183 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.lo) = q11EdgeS000G019082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082F04.l.hi = N3.frac (4249344182247) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249344182247 : Int) * 2199023255552 = (4249344182247 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F04LogValue.hi) = q11EdgeS000G019082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082F04.a.lo = N3.frac (860828288149) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860828288149 : Int) * 549755813888 = (860828288149 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G019082F04AtanValue.lo = q11EdgeS000G019082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082F04.a.hi = N3.frac (430414144075) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430414144075 : Int) * 274877906944 = (430414144075 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G019082F04AtanValue.hi = q11EdgeS000G019082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082F04_exact : edge (q11EdgeS000G019082X + frequencyEdge 4) q11EdgeS000G019082Y = q11EdgeS000G019082F04 := by
  rw [q11EdgeS000G019082F04U_exact]
  exact q11EdgeS000G019082F04AtU_exact

end Li2Lean.P0.Q11Data
end
