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
def q11EdgeS000G019082E0U : Rat := ((751989498924129139801 : Rat) / 312569913953867245000)
def q11EdgeS000G019082E0LogArgument : Rat := ((565602780168873826801422536825336202319601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082E0AtanArgument : Rat := ((751989498924129139801 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082E0U_exact : q11EdgeS000G019082X = q11EdgeS000G019082E0U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082E0U = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751989498924129139801 : Int) * 312569913953867245000 = (751989498924129139801 : Int) * 312569913953867245000 := rfl
  have hBridge6 : q11EdgeS000G019082X = q11EdgeS000G019082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G019082E0LogArgument_exact : q11EdgeS000G019082E0U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082E0LogArgument := by
  have hBridge1 : q11EdgeS000G019082E0U = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751989498924129139801 : Int) * (751989498924129139801 : Int) * (97699951109127973476262091083890025000000 : Int) = (565488206492162820706266286825336202319601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082E0U * q11EdgeS000G019082E0U) = N3.frac (565488206492162820706266286825336202319601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0U ^ 2) = (q11EdgeS000G019082E0U * q11EdgeS000G019082E0U) := pow_two q11EdgeS000G019082E0U
  have hBridge8 : (q11EdgeS000G019082E0U ^ 2) = N3.frac (565488206492162820706266286825336202319601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((565488206492162820706266286825336202319601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (565602780168873826801422536825336202319601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082E0U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (565602780168873826801422536825336202319601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082E0LogArgument = N3.frac (565602780168873826801422536825336202319601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565602780168873826801422536825336202319601 : Int) * 97699951109127973476262091083890025000000 = (565602780168873826801422536825336202319601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082E0U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082E0AtanArgument_exact : q11EdgeS000G019082E0U / q11EdgeS000G019082Y = q11EdgeS000G019082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G019082E0U = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751989498924129139801 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (751989498924129139801 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082E0U / q11EdgeS000G019082Y) = N3.frac (751989498924129139801) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082E0AtanArgument = N3.frac (751989498924129139801) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751989498924129139801 : Int) * 10703909412500000000 = (751989498924129139801 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082E0U / q11EdgeS000G019082Y) = q11EdgeS000G019082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082E0LogK : Int := 3
def q11EdgeS000G019082E0LogDown : Rat := ((397829544973 : Rat) / 549755813888)
def q11EdgeS000G019082E0LogUp : Rat := ((795659089947 : Rat) / 1099511627776)
def q11EdgeS000G019082E0LogY : Rat := ((-151926268915 : Rat) / 947585358861)
theorem q11EdgeS000G019082E0LogK_exact : logRed q11EdgeS000G019082E0LogArgument = q11EdgeS000G019082E0LogK := by
  have hBridge1 : q11EdgeS000G019082E0LogArgument = N3.frac (565602780168873826801422536825336202319601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (33915059354735985709915001022752530840401 : Int) * 565602780168873826801422536825336202319601 + (-196340444829955039458300385608850921122245 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082E0LogArgument.num = (565602780168873826801422536825336202319601 : Int) ∧ q11EdgeS000G019082E0LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (33915059354735985709915001022752530840401) (-196340444829955039458300385608850921122245) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 565602780168873826801422536825336202319601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (565602780168873826801422536825336202319601 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 565602780168873826801422536825336202319601 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390799804436511893905048364335560100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565602780168873826801422536825336202319601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (565602780168873826801422536825336202319601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082E0LogArgument / pow2z (2 : Int)) = N3.frac (565602780168873826801422536825336202319601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390799804436511893905048364335560100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390799804436511893905048364335560099999999 rfl
  have hInt41 : (4 : Int) * 390799804436511893905048364335560100000000 < (565602780168873826801422536825336202319601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133609122760573904784074153133768206958802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G019082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G019082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 565602780168873826801422536825336202319601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G019082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G019082E0LogDown_exact : rdn (q11EdgeS000G019082E0LogArgument / pow2z q11EdgeS000G019082E0LogK) = q11EdgeS000G019082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G019082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogArgument = N3.frac (565602780168873826801422536825336202319601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781599608873023787810096728671120200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565602780168873826801422536825336202319601 : Int) * 1 * (781599608873023787810096728671120200000000 : Int) = (565602780168873826801422536825336202319601 : Int) * 97699951109127973476262091083890025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E0LogArgument / pow2z q11EdgeS000G019082E0LogK) = N3.frac (565602780168873826801422536825336202319601) (781599608873023787810096728671120200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781599608873023787810096728671120200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795659089946 : Int) * 781599608873023787810096728671120200000000 ≤ (565602780168873826801422536825336202319601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49899797003017572501526946509053300837376 rfl
  have hInt18 : (565602780168873826801422536825336202319601 : Int) * 1099511627776 < ((795659089946 : Int)+1) * 781599608873023787810096728671120200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731699811870006215308569782162066899162623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082E0LogArgument / pow2z q11EdgeS000G019082E0LogK)) = N3.frac (795659089946) 1099511627776 := root129_rdn_cert (795659089946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082E0LogDown = N3.frac (397829544973) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795659089946 : Int) * 549755813888 = (397829544973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082E0LogArgument / pow2z q11EdgeS000G019082E0LogK)) = q11EdgeS000G019082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082E0LogUp_exact : rup (q11EdgeS000G019082E0LogArgument / pow2z q11EdgeS000G019082E0LogK) = q11EdgeS000G019082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G019082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogArgument = N3.frac (565602780168873826801422536825336202319601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781599608873023787810096728671120200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565602780168873826801422536825336202319601 : Int) * 1 * (781599608873023787810096728671120200000000 : Int) = (565602780168873826801422536825336202319601 : Int) * 97699951109127973476262091083890025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E0LogArgument / pow2z q11EdgeS000G019082E0LogK) = N3.frac (565602780168873826801422536825336202319601) (781599608873023787810096728671120200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781599608873023787810096728671120200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795659089947 : Int)-1) * 781599608873023787810096728671120200000000 < (565602780168873826801422536825336202319601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49899797003017572501526946509053300837375 rfl
  have hInt18 : (565602780168873826801422536825336202319601 : Int) * 1099511627776 ≤ (795659089947 : Int) * 781599608873023787810096728671120200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731699811870006215308569782162066899162624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082E0LogArgument / pow2z q11EdgeS000G019082E0LogK)) = N3.frac (795659089947) 1099511627776 := root129_rup_cert (795659089947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082E0LogUp = N3.frac (795659089947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795659089947 : Int) * 1099511627776 = (795659089947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082E0LogArgument / pow2z q11EdgeS000G019082E0LogK)) = q11EdgeS000G019082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082E0LogY_exact : logCoordinate q11EdgeS000G019082E0LogDown = q11EdgeS000G019082E0LogY := by
  have hBridge1 : q11EdgeS000G019082E0LogDown = N3.frac (397829544973) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397829544973 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151926268915 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082E0LogDown - (1 : Rat)) = N3.frac (-151926268915) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397829544973 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947585358861 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082E0LogDown + (1 : Rat)) = N3.frac (947585358861) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151926268915 : Int) * 549755813888 * (947585358861 : Int) = (-151926268915 : Int) * 549755813888 * (947585358861 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082E0LogDown - (1 : Rat)) / (q11EdgeS000G019082E0LogDown + (1 : Rat))) = N3.frac (-151926268915) (947585358861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082E0LogDown = ((q11EdgeS000G019082E0LogDown - (1 : Rat)) / (q11EdgeS000G019082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082E0LogDown = N3.frac (-151926268915) (947585358861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt23 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151926268915 : Int) * 947585358861 = (-151926268915 : Int) * 947585358861 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082E0LogDown = q11EdgeS000G019082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082E0LogH0 : Rat := ((15111803009222954840632588401023302071676895851734077965159360110746790177574631716840390757140016986986604958449991593684 : Rat) / 14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759)
def q11EdgeS000G019082E0LogH1 : Rat := ((5648923536143160384288143253541711086031343454367341103854057849426260592645741848669928809891173 : Rat) / 16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479)
def q11EdgeS000G019082E0LogH2 : Rat := ((18929588951797364974300396385389438516545351065856031323533680455624475424 : Rat) / 92907232950307598414249572951866388671221293156576172494520522670405118995)
def q11EdgeS000G019082E0LogH3 : Rat := ((3016623584776768179394655476092078314362544411917 : Rat) / 20693923426139598399237281952441556959679707370719)
def q11EdgeS000G019082E0LogH4 : Rat := ((373512313195663989662428 : Rat) / 3292366045201677221130177)
def q11EdgeS000G019082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082E0LogP1 : Rat := ((23081591186432895277225 : Rat) / 897918012327730151217321)
def q11EdgeS000G019082E0LogP2 : Rat := ((532759851697616710226702571398743709603700625 : Rat) / 806256756862581755814439556588632089338170417041)
def q11EdgeS000G019082E0LogP3 : Rat := ((12296945097429006219669963806486159401304999413168310126945280765625 : Rat) / 723952464547851416214931737287270561074451634986307837619640436392767161)
def q11EdgeS000G019082E0LogP4 : Rat := ((283833059580866550677645550706950224698167053579874307108356691552134084040690694625390625 : Rat) / 650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681)
def q11EdgeS000G019082E0LogP5 : Rat := ((6551318646440012221376245038190987257617505186519805622548924075530185591787434502268800068237367542133291015625 : Rat) / 583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601)
def q11EdgeS000G019082E0LogP6 : Rat := ((151214858729183271268290179113190382536899737213867603872589855383467160231147158723732354799955003313353967682678996163360586181640625 : Rat) / 524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921)
theorem q11EdgeS000G019082E0LogH6_exact : hsum (q11EdgeS000G019082E0LogY ^ 2) 6 0 = q11EdgeS000G019082E0LogH6 := by
  have hBridge1 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt2 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge6 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge8 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082E0LogH5_exact : hsum (q11EdgeS000G019082E0LogY ^ 2) 5 1 = q11EdgeS000G019082E0LogH5 := by
  have hBridge1 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt2 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge6 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge8 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23081591186432895277225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897918012327730151217321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH6)) = q11EdgeS000G019082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 5 0 q11EdgeS000G019082E0LogH6 q11EdgeS000G019082E0LogH5 q11EdgeS000G019082E0LogH6_exact hBridge32
theorem q11EdgeS000G019082E0LogH4_exact : hsum (q11EdgeS000G019082E0LogY ^ 2) 4 2 = q11EdgeS000G019082E0LogH4 := by
  have hBridge1 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt2 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge6 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge8 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogH4 = N3.frac (373512313195663989662428) (3292366045201677221130177) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9877098135605031663390531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23081591186432895277225 : Int) * (1 : Int) * (9877098135605031663390531 : Int) = (23081591186432895277225 : Int) * 897918012327730151217321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH5) = N3.frac (23081591186432895277225) (9877098135605031663390531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9877098135605031663390531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3292366045201677221130177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9877098135605031663390531 + (23081591186432895277225 : Int) * 9) * (3292366045201677221130177 : Int) = (373512313195663989662428 : Int) * 9 * 9877098135605031663390531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH5)) = N3.frac (373512313195663989662428) (3292366045201677221130177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3292366045201677221130177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3292366045201677221130177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (373512313195663989662428 : Int) * 3292366045201677221130177 = (373512313195663989662428 : Int) * 3292366045201677221130177 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH5)) = q11EdgeS000G019082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 4 1 q11EdgeS000G019082E0LogH5 q11EdgeS000G019082E0LogH4 q11EdgeS000G019082E0LogH5_exact hBridge32
theorem q11EdgeS000G019082E0LogH3_exact : hsum (q11EdgeS000G019082E0LogY ^ 2) 3 3 = q11EdgeS000G019082E0LogH3 := by
  have hBridge1 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt2 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge6 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge8 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogH3 = N3.frac (3016623584776768179394655476092078314362544411917) (20693923426139598399237281952441556959679707370719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E0LogH4 = N3.frac (373512313195663989662428) (3292366045201677221130177) := rfl
  have hInt19 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3292366045201677221130177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2956274775162799771319611707491650994239958195817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23081591186432895277225 : Int) * (373512313195663989662428 : Int) * (2956274775162799771319611707491650994239958195817 : Int) = (8621258516281201153577681228632474303226602300 : Int) * 897918012327730151217321 * 3292366045201677221130177 := rfl
  have hBridge23 : ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH4) = N3.frac (8621258516281201153577681228632474303226602300) (2956274775162799771319611707491650994239958195817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2956274775162799771319611707491650994239958195817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20693923426139598399237281952441556959679707370719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2956274775162799771319611707491650994239958195817 + (8621258516281201153577681228632474303226602300 : Int) * 7) * (20693923426139598399237281952441556959679707370719 : Int) = (3016623584776768179394655476092078314362544411917 : Int) * 7 * 2956274775162799771319611707491650994239958195817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH4)) = N3.frac (3016623584776768179394655476092078314362544411917) (20693923426139598399237281952441556959679707370719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20693923426139598399237281952441556959679707370719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20693923426139598399237281952441556959679707370719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3016623584776768179394655476092078314362544411917 : Int) * 20693923426139598399237281952441556959679707370719 = (3016623584776768179394655476092078314362544411917 : Int) * 20693923426139598399237281952441556959679707370719 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH4)) = q11EdgeS000G019082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 3 2 q11EdgeS000G019082E0LogH4 q11EdgeS000G019082E0LogH3 q11EdgeS000G019082E0LogH4_exact hBridge32
theorem q11EdgeS000G019082E0LogH2_exact : hsum (q11EdgeS000G019082E0LogY ^ 2) 2 4 = q11EdgeS000G019082E0LogH2 := by
  have hBridge1 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt2 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge6 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge8 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogH2 = N3.frac (18929588951797364974300396385389438516545351065856031323533680455624475424) (92907232950307598414249572951866388671221293156576172494520522670405118995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E0LogH3 = N3.frac (3016623584776768179394655476092078314362544411917) (20693923426139598399237281952441556959679707370719) := rfl
  have hInt19 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20693923426139598399237281952441556959679707370719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18581446590061519682849914590373277734244258631315234498904104534081023799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23081591186432895277225 : Int) * (3016623584776768179394655476092078314362544411917 : Int) * (18581446590061519682849914590373277734244258631315234498904104534081023799 : Int) = (69628472347169058290096359003232156460218486908159364925915184308690325 : Int) * 897918012327730151217321 * 20693923426139598399237281952441556959679707370719 := rfl
  have hBridge23 : ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH3) = N3.frac (69628472347169058290096359003232156460218486908159364925915184308690325) (18581446590061519682849914590373277734244258631315234498904104534081023799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18581446590061519682849914590373277734244258631315234498904104534081023799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92907232950307598414249572951866388671221293156576172494520522670405118995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18581446590061519682849914590373277734244258631315234498904104534081023799 + (69628472347169058290096359003232156460218486908159364925915184308690325 : Int) * 5) * (92907232950307598414249572951866388671221293156576172494520522670405118995 : Int) = (18929588951797364974300396385389438516545351065856031323533680455624475424 : Int) * 5 * 18581446590061519682849914590373277734244258631315234498904104534081023799 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH3)) = N3.frac (18929588951797364974300396385389438516545351065856031323533680455624475424) (92907232950307598414249572951866388671221293156576172494520522670405118995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92907232950307598414249572951866388671221293156576172494520522670405118995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92907232950307598414249572951866388671221293156576172494520522670405118995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18929588951797364974300396385389438516545351065856031323533680455624475424 : Int) * 92907232950307598414249572951866388671221293156576172494520522670405118995 = (18929588951797364974300396385389438516545351065856031323533680455624475424 : Int) * 92907232950307598414249572951866388671221293156576172494520522670405118995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH3)) = q11EdgeS000G019082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 2 3 q11EdgeS000G019082E0LogH3 q11EdgeS000G019082E0LogH2 q11EdgeS000G019082E0LogH3_exact hBridge32
theorem q11EdgeS000G019082E0LogH1_exact : hsum (q11EdgeS000G019082E0LogY ^ 2) 1 5 = q11EdgeS000G019082E0LogH1 := by
  have hBridge1 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt2 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge6 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge8 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogH1 = N3.frac (5648923536143160384288143253541711086031343454367341103854057849426260592645741848669928809891173) (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E0LogH2 = N3.frac (18929588951797364974300396385389438516545351065856031323533680455624475424) (92907232950307598414249572951866388671221293156576172494520522670405118995) := rfl
  have hInt19 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92907232950307598414249572951866388671221293156576172494520522670405118995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23081591186432895277225 : Int) * (18929588951797364974300396385389438516545351065856031323533680455624475424 : Int) * (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 : Int) = (87385006702520713581176152639577079666932527851429054128230721818084350467986826892633535883680 : Int) * 897918012327730151217321 * 92907232950307598414249572951866388671221293156576172494520522670405118995 := rfl
  have hBridge23 : ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH2) = N3.frac (87385006702520713581176152639577079666932527851429054128230721818084350467986826892633535883680) (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 + (87385006702520713581176152639577079666932527851429054128230721818084350467986826892633535883680 : Int) * 3) * (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 : Int) = (5648923536143160384288143253541711086031343454367341103854057849426260592645741848669928809891173 : Int) * 3 * 16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH2)) = N3.frac (5648923536143160384288143253541711086031343454367341103854057849426260592645741848669928809891173) (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5648923536143160384288143253541711086031343454367341103854057849426260592645741848669928809891173 : Int) * 16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 = (5648923536143160384288143253541711086031343454367341103854057849426260592645741848669928809891173 : Int) * 16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH2)) = q11EdgeS000G019082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 1 4 q11EdgeS000G019082E0LogH2 q11EdgeS000G019082E0LogH1 q11EdgeS000G019082E0LogH2_exact hBridge32
theorem q11EdgeS000G019082E0LogH0_exact : hsum (q11EdgeS000G019082E0LogY ^ 2) 0 6 = q11EdgeS000G019082E0LogH0 := by
  have hBridge1 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt2 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge6 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge8 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E0LogH0 = N3.frac (15111803009222954840632588401023302071676895851734077965159360110746790177574631716840390757140016986986604958449991593684) (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E0LogH1 = N3.frac (5648923536143160384288143253541711086031343454367341103854057849426260592645741848669928809891173) (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479) := rfl
  have hInt19 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23081591186432895277225 : Int) * (5648923536143160384288143253541711086031343454367341103854057849426260592645741848669928809891173 : Int) * (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 : Int) = (130386143704675315480371100927097775194721997279752407878690871551790331540819659861139645855427321165680031657915434925 : Int) * 897918012327730151217321 * 16684615588321919012120901302706402019093232779547736149177481382824528726533265065331885822022479 := rfl
  have hBridge23 : ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH1) = N3.frac (130386143704675315480371100927097775194721997279752407878690871551790331540819659861139645855427321165680031657915434925) (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 + (130386143704675315480371100927097775194721997279752407878690871551790331540819659861139645855427321165680031657915434925 : Int) * 1) * (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 : Int) = (15111803009222954840632588401023302071676895851734077965159360110746790177574631716840390757140016986986604958449991593684 : Int) * 1 * 14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH1)) = N3.frac (15111803009222954840632588401023302071676895851734077965159360110746790177574631716840390757140016986986604958449991593684) (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15111803009222954840632588401023302071676895851734077965159360110746790177574631716840390757140016986986604958449991593684 : Int) * 14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 = (15111803009222954840632588401023302071676895851734077965159360110746790177574631716840390757140016986986604958449991593684 : Int) * 14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082E0LogY ^ 2) * q11EdgeS000G019082E0LogH1)) = q11EdgeS000G019082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 0 5 q11EdgeS000G019082E0LogH1 q11EdgeS000G019082E0LogH0 q11EdgeS000G019082E0LogH1_exact hBridge32
theorem q11EdgeS000G019082E0LogP0_exact : (q11EdgeS000G019082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082E0LogP0 := by
  have hBridge1 : q11EdgeS000G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082E0LogP1_exact : (q11EdgeS000G019082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082E0LogP1 := by
  have hBridge1 : q11EdgeS000G019082E0LogP1 = N3.frac (23081591186432895277225) (897918012327730151217321) := rfl
  have hBridge2 : q11EdgeS000G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt4 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge8 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge10 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23081591186432895277225 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 1 * 897918012327730151217321 := rfl
  have hBridge15 : (q11EdgeS000G019082E0LogP0 * (q11EdgeS000G019082E0LogY ^ 2)) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23081591186432895277225 : Int) * 897918012327730151217321 = (23081591186432895277225 : Int) * 897918012327730151217321 := rfl
  have hBridge19 : (q11EdgeS000G019082E0LogP0 * (q11EdgeS000G019082E0LogY ^ 2)) = q11EdgeS000G019082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 0 q11EdgeS000G019082E0LogP0 q11EdgeS000G019082E0LogP1 q11EdgeS000G019082E0LogP0_exact hBridge19
theorem q11EdgeS000G019082E0LogP2_exact : (q11EdgeS000G019082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082E0LogP2 := by
  have hBridge1 : q11EdgeS000G019082E0LogP2 = N3.frac (532759851697616710226702571398743709603700625) (806256756862581755814439556588632089338170417041) := rfl
  have hBridge2 : q11EdgeS000G019082E0LogP1 = N3.frac (23081591186432895277225) (897918012327730151217321) := rfl
  have hBridge3 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt4 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge8 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge10 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge9.trans hBridge8
  have hInt11 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806256756862581755814439556588632089338170417041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23081591186432895277225 : Int) * (23081591186432895277225 : Int) * (806256756862581755814439556588632089338170417041 : Int) = (532759851697616710226702571398743709603700625 : Int) * 897918012327730151217321 * 897918012327730151217321 := rfl
  have hBridge15 : (q11EdgeS000G019082E0LogP1 * (q11EdgeS000G019082E0LogY ^ 2)) = N3.frac (532759851697616710226702571398743709603700625) (806256756862581755814439556588632089338170417041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806256756862581755814439556588632089338170417041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806256756862581755814439556588632089338170417041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532759851697616710226702571398743709603700625 : Int) * 806256756862581755814439556588632089338170417041 = (532759851697616710226702571398743709603700625 : Int) * 806256756862581755814439556588632089338170417041 := rfl
  have hBridge19 : (q11EdgeS000G019082E0LogP1 * (q11EdgeS000G019082E0LogY ^ 2)) = q11EdgeS000G019082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 1 q11EdgeS000G019082E0LogP1 q11EdgeS000G019082E0LogP2 q11EdgeS000G019082E0LogP1_exact hBridge19
theorem q11EdgeS000G019082E0LogP3_exact : (q11EdgeS000G019082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082E0LogP3 := by
  have hBridge1 : q11EdgeS000G019082E0LogP3 = N3.frac (12296945097429006219669963806486159401304999413168310126945280765625) (723952464547851416214931737287270561074451634986307837619640436392767161) := rfl
  have hBridge2 : q11EdgeS000G019082E0LogP2 = N3.frac (532759851697616710226702571398743709603700625) (806256756862581755814439556588632089338170417041) := rfl
  have hBridge3 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt4 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge8 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge10 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge9.trans hBridge8
  have hInt11 : (806256756862581755814439556588632089338170417041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (723952464547851416214931737287270561074451634986307837619640436392767161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532759851697616710226702571398743709603700625 : Int) * (23081591186432895277225 : Int) * (723952464547851416214931737287270561074451634986307837619640436392767161 : Int) = (12296945097429006219669963806486159401304999413168310126945280765625 : Int) * 806256756862581755814439556588632089338170417041 * 897918012327730151217321 := rfl
  have hBridge15 : (q11EdgeS000G019082E0LogP2 * (q11EdgeS000G019082E0LogY ^ 2)) = N3.frac (12296945097429006219669963806486159401304999413168310126945280765625) (723952464547851416214931737287270561074451634986307837619640436392767161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (723952464547851416214931737287270561074451634986307837619640436392767161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (723952464547851416214931737287270561074451634986307837619640436392767161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12296945097429006219669963806486159401304999413168310126945280765625 : Int) * 723952464547851416214931737287270561074451634986307837619640436392767161 = (12296945097429006219669963806486159401304999413168310126945280765625 : Int) * 723952464547851416214931737287270561074451634986307837619640436392767161 := rfl
  have hBridge19 : (q11EdgeS000G019082E0LogP2 * (q11EdgeS000G019082E0LogY ^ 2)) = q11EdgeS000G019082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 2 q11EdgeS000G019082E0LogP2 q11EdgeS000G019082E0LogP3 q11EdgeS000G019082E0LogP2_exact hBridge19
theorem q11EdgeS000G019082E0LogP4_exact : (q11EdgeS000G019082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082E0LogP4 := by
  have hBridge1 : q11EdgeS000G019082E0LogP4 = N3.frac (283833059580866550677645550706950224698167053579874307108356691552134084040690694625390625) (650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681) := rfl
  have hBridge2 : q11EdgeS000G019082E0LogP3 = N3.frac (12296945097429006219669963806486159401304999413168310126945280765625) (723952464547851416214931737287270561074451634986307837619640436392767161) := rfl
  have hBridge3 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt4 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge8 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge10 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge9.trans hBridge8
  have hInt11 : (723952464547851416214931737287270561074451634986307837619640436392767161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12296945097429006219669963806486159401304999413168310126945280765625 : Int) * (23081591186432895277225 : Int) * (650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681 : Int) = (283833059580866550677645550706950224698167053579874307108356691552134084040690694625390625 : Int) * 723952464547851416214931737287270561074451634986307837619640436392767161 * 897918012327730151217321 := rfl
  have hBridge15 : (q11EdgeS000G019082E0LogP3 * (q11EdgeS000G019082E0LogY ^ 2)) = N3.frac (283833059580866550677645550706950224698167053579874307108356691552134084040690694625390625) (650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283833059580866550677645550706950224698167053579874307108356691552134084040690694625390625 : Int) * 650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681 = (283833059580866550677645550706950224698167053579874307108356691552134084040690694625390625 : Int) * 650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681 := rfl
  have hBridge19 : (q11EdgeS000G019082E0LogP3 * (q11EdgeS000G019082E0LogY ^ 2)) = q11EdgeS000G019082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 3 q11EdgeS000G019082E0LogP3 q11EdgeS000G019082E0LogP4 q11EdgeS000G019082E0LogP3_exact hBridge19
theorem q11EdgeS000G019082E0LogP5_exact : (q11EdgeS000G019082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082E0LogP5 := by
  have hBridge1 : q11EdgeS000G019082E0LogP5 = N3.frac (6551318646440012221376245038190987257617505186519805622548924075530185591787434502268800068237367542133291015625) (583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601) := rfl
  have hBridge2 : q11EdgeS000G019082E0LogP4 = N3.frac (283833059580866550677645550706950224698167053579874307108356691552134084040690694625390625) (650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681) := rfl
  have hBridge3 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt4 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge8 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge10 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge9.trans hBridge8
  have hInt11 : (650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283833059580866550677645550706950224698167053579874307108356691552134084040690694625390625 : Int) * (23081591186432895277225 : Int) * (583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601 : Int) = (6551318646440012221376245038190987257617505186519805622548924075530185591787434502268800068237367542133291015625 : Int) * 650049957986568273199515635170379299445190887514846862954966807123033586748049288259683863195681 * 897918012327730151217321 := rfl
  have hBridge15 : (q11EdgeS000G019082E0LogP4 * (q11EdgeS000G019082E0LogY ^ 2)) = N3.frac (6551318646440012221376245038190987257617505186519805622548924075530185591787434502268800068237367542133291015625) (583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6551318646440012221376245038190987257617505186519805622548924075530185591787434502268800068237367542133291015625 : Int) * 583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601 = (6551318646440012221376245038190987257617505186519805622548924075530185591787434502268800068237367542133291015625 : Int) * 583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601 := rfl
  have hBridge19 : (q11EdgeS000G019082E0LogP4 * (q11EdgeS000G019082E0LogY ^ 2)) = q11EdgeS000G019082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 4 q11EdgeS000G019082E0LogP4 q11EdgeS000G019082E0LogP5 q11EdgeS000G019082E0LogP4_exact hBridge19
theorem q11EdgeS000G019082E0LogP6_exact : (q11EdgeS000G019082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082E0LogP6 := by
  have hBridge1 : q11EdgeS000G019082E0LogP6 = N3.frac (151214858729183271268290179113190382536899737213867603872589855383467160231147158723732354799955003313353967682678996163360586181640625) (524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921) := rfl
  have hBridge2 : q11EdgeS000G019082E0LogP5 = N3.frac (6551318646440012221376245038190987257617505186519805622548924075530185591787434502268800068237367542133291015625) (583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601) := rfl
  have hBridge3 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hInt4 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge8 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge10 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge9.trans hBridge8
  have hInt11 : (583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6551318646440012221376245038190987257617505186519805622548924075530185591787434502268800068237367542133291015625 : Int) * (23081591186432895277225 : Int) * (524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921 : Int) = (151214858729183271268290179113190382536899737213867603872589855383467160231147158723732354799955003313353967682678996163360586181640625 : Int) * 583691566189023877603333141562189777785019760563155541192753346981623370624693976245944848491607389577438633511379590601 * 897918012327730151217321 := rfl
  have hBridge15 : (q11EdgeS000G019082E0LogP5 * (q11EdgeS000G019082E0LogY ^ 2)) = N3.frac (151214858729183271268290179113190382536899737213867603872589855383467160231147158723732354799955003313353967682678996163360586181640625) (524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151214858729183271268290179113190382536899737213867603872589855383467160231147158723732354799955003313353967682678996163360586181640625 : Int) * 524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921 = (151214858729183271268290179113190382536899737213867603872589855383467160231147158723732354799955003313353967682678996163360586181640625 : Int) * 524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921 := rfl
  have hBridge19 : (q11EdgeS000G019082E0LogP5 * (q11EdgeS000G019082E0LogY ^ 2)) = q11EdgeS000G019082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0LogY ^ 2) 5 q11EdgeS000G019082E0LogP5 q11EdgeS000G019082E0LogP6 q11EdgeS000G019082E0LogP5_exact hBridge19
def q11EdgeS000G019082E0LogPositive : QI := ⟨((1930732491197 : Rat) / 1099511627776), ((120670780713 : Rat) / 68719476736)⟩
theorem q11EdgeS000G019082E0LogPositive_exact : logPos q11EdgeS000G019082E0LogArgument q11EdgeS000G019082E0LogK = q11EdgeS000G019082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082E0LogArgument q11EdgeS000G019082E0LogK q11EdgeS000G019082E0LogDown q11EdgeS000G019082E0LogUp q11EdgeS000G019082E0LogY q11EdgeS000G019082E0LogH0 q11EdgeS000G019082E0LogP6 q11EdgeS000G019082E0LogPositive
    q11EdgeS000G019082E0LogDown_exact q11EdgeS000G019082E0LogUp_exact q11EdgeS000G019082E0LogY_exact q11EdgeS000G019082E0LogH0_exact q11EdgeS000G019082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E0LogDown = N3.frac (397829544973) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G019082E0LogUp = N3.frac (795659089947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082E0LogY = N3.frac (-151926268915) (947585358861) := rfl
  have hBridge7 : q11EdgeS000G019082E0LogH0 = N3.frac (15111803009222954840632588401023302071676895851734077965159360110746790177574631716840390757140016986986604958449991593684) (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759) := rfl
  have hBridge8 : q11EdgeS000G019082E0LogP6 = N3.frac (151214858729183271268290179113190382536899737213867603872589855383467160231147158723732354799955003313353967682678996163360586181640625) (524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397829544973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397829544972 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947585358861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947585358860 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151926268915 : Int) * 1 < (0 : Int) * 947585358861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151926268914 rfl
  have hBridge16 : q11EdgeS000G019082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082E0LogY) = N3.frac (151926268915) (947585358861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151926268915) (947585358861))
  have hInt18 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151926268915 : Int) * (15111803009222954840632588401023302071676895851734077965159360110746790177574631716840390757140016986986604958449991593684 : Int) * (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 : Int) = (-2295879847769712862308847594126376051722860684162999498004376945014641025991284100694781340302934677072595000420345824441524799532860 : Int) * 947585358861 * 14981416865518279525152217300096204296482173854454325557280669239194999846033812056979251111284589665820924926792076158759 := rfl
  have hBridge22 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0) = N3.frac (-2295879847769712862308847594126376051722860684162999498004376945014641025991284100694781340302934677072595000420345824441524799532860) (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2295879847769712862308847594126376051722860684162999498004376945014641025991284100694781340302934677072595000420345824441524799532860 : Int) * (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 : Int) = (-4591759695539425724617695188252752103445721368325998996008753890029282051982568201389562680605869354145190000840691648883049599065720 : Int) * 1 * 14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) = N3.frac (-4591759695539425724617695188252752103445721368325998996008753890029282051982568201389562680605869354145190000840691648883049599065720) (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496636281642502470881592267601996927721565475248851357373928437396434245053137758827654262390721147150211299336059760701297938494028772512048453549116649981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151926268915 : Int) * (151214858729183271268290179113190382536899737213867603872589855383467160231147158723732354799955003313353967682678996163360586181640625 : Int) * (496636281642502470881592267601996927721565475248851357373928437396434245053137758827654262390721147150211299336059760701297938494028772512048453549116649981 : Int) = (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875 : Int) * 947585358861 * 524107170924908061649519943850546766327561500207162240359946284065018757363657584858487315110628343879454810292508940434100439931310434759999921 := rfl
  have hBridge32 : ((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) = N3.frac (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875) (496636281642502470881592267601996927721565475248851357373928437396434245053137758827654262390721147150211299336059760701297938494028772512048453549116649981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947585358861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151926268915 : Int) * (-151926268915 : Int) * (897918012327730151217321 : Int) = (23081591186432895277225 : Int) * 947585358861 * 947585358861 := rfl
  have hBridge37 : (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) = N3.frac (23081591186432895277225) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082E0LogY ^ 2) = (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogY) := pow_two q11EdgeS000G019082E0LogY
  have hBridge39 : (q11EdgeS000G019082E0LogY ^ 2) = N3.frac (23081591186432895277225) (897918012327730151217321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 897918012327730151217321 - (23081591186432895277225 : Int) * 1) * (897918012327730151217321 : Int) = (874836421141297255940096 : Int) * 1 * 897918012327730151217321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2)) = N3.frac (874836421141297255940096) (897918012327730151217321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (496636281642502470881592267601996927721565475248851357373928437396434245053137758827654262390721147150211299336059760701297938494028772512048453549116649981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (897918012327730151217321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (483869909363695277270829384757567666984956667819165865151500748505140169046623623812202912221395335205901751973731273366789610670905530413087391040464224256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (874836421141297255940096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875 : Int) * 897918012327730151217321 * (483869909363695277270829384757567666984956667819165865151500748505140169046623623812202912221395335205901751973731273366789610670905530413087391040464224256 : Int) = (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875 : Int) * 496636281642502470881592267601996927721565475248851357373928437396434245053137758827654262390721147150211299336059760701297938494028772512048453549116649981 * (874836421141297255940096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))) = N3.frac (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875) (483869909363695277270829384757567666984956667819165865151500748505140169046623623812202912221395335205901751973731273366789610670905530413087391040464224256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (483869909363695277270829384757567666984956667819165865151500748505140169046623623812202912221395335205901751973731273366789610670905530413087391040464224256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875 : Int) * (241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128 : Int) = (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875 : Int) * 1 * 483869909363695277270829384757567666984956667819165865151500748505140169046623623812202912221395335205901751973731273366789610670905530413087391040464224256 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2)))) = N3.frac (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875) (241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G019082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G019082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G019082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795659089947 : Int) * 549755813888 - (397829544973 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G019082E0LogUp - q11EdgeS000G019082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795659089946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397829544973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795659089946 : Int) = (1 : Int) * 1099511627776 * (397829544973 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082E0LogUp - q11EdgeS000G019082E0LogDown) / q11EdgeS000G019082E0LogDown) = N3.frac (1) (795659089946) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4591759695539425724617695188252752103445721368325998996008753890029282051982568201389562680605869354145190000840691648883049599065720 : Int) * 241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128 - (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875 : Int) * 14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499) * (2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408 : Int) = (-860793989992686582968411584046994354245322477605010693649410281963899298361282837446461876940836953273394188306838621709324934174192926831208532172144056865 : Int) * 14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 * 241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) = N3.frac (-860793989992686582968411584046994354245322477605010693649410281963899298361282837446461876940836953273394188306838621709324934174192926831208532172144056865) (2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1268999338865434658522396858294783672531729542257982377211215074910293068769659963115270622834050342384557550361405374296828679413786133419027638779904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-860793989992686582968411584046994354245322477605010693649410281963899298361282837446461876940836953273394188306838621709324934174192926831208532172144056865 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408) * (1268999338865434658522396858294783672531729542257982377211215074910293068769659963115270622834050342384557550361405374296828679413786133419027638779904000000000000000000000 : Int) = (2228351381614590091215456732604518939173328884534237584647455893404495421270539066286112229196040861133307910072167994671017724948317176168055861996485748808261009703964779 : Int) * 2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) + ((q11EdgeS000G019082E0LogK : Rat) * L2.lo)) = N3.frac (2228351381614590091215456732604518939173328884534237584647455893404495421270539066286112229196040861133307910072167994671017724948317176168055861996485748808261009703964779) (1268999338865434658522396858294783672531729542257982377211215074910293068769659963115270622834050342384557550361405374296828679413786133419027638779904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4591759695539425724617695188252752103445721368325998996008753890029282051982568201389562680605869354145190000840691648883049599065720 : Int) * 241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128 + (22973509291233632829025646864204078280892749386346882453153781766489592230348656795199949927824154863284330904740908558736973686343966629638671875 : Int) * 14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499) * (2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408 : Int) = (-860793989487269378561271661808430123232832755425370207149778867994516099498511808378791427446438054861262781314583341805024945881979505731641266320093275615 : Int) * 14196171276758376680596672505961514278106030751762493666529526772320837775860789545552512243917640945186053212917209640428889423413499 * 241934954681847638635414692378783833492478333909582932575750374252570084523311811906101456110697667602950875986865636683394805335452765206543695520232112128 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) = N3.frac (-860793989487269378561271661808430123232832755425370207149778867994516099498511808378791427446438054861262781314583341805024945881979505731641266320093275615) (2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795659089946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (380183500214332003569937373738088881202465953286487465476179159539752989965204275852445145316810620518922805122217429073906122669997202467425807246079033344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-860793989487269378561271661808430123232832755425370207149778867994516099498511808378791427446438054861262781314583341805024945881979505731641266320093275615 : Int) * 795659089946 + (1 : Int) * 2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408) * (380183500214332003569937373738088881202465953286487465476179159539752989965204275852445145316810620518922805122217429073906122669997202467425807246079033344 : Int) = (-122970569926274946262160375188733092899936548847667267528635980354556460014781234186227528569303303570835620113789760322371699741876506700375896626182047081 : Int) * 2661284501500324024989561616166622168417261673005412258333254116778270929756429930967116017217674343632459635855522003517342858689980417271980650722553233408 * 795659089946 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) + ((q11EdgeS000G019082E0LogUp - q11EdgeS000G019082E0LogDown) / q11EdgeS000G019082E0LogDown)) = N3.frac (-122970569926274946262160375188733092899936548847667267528635980354556460014781234186227528569303303570835620113789760322371699741876506700375896626182047081) (380183500214332003569937373738088881202465953286487465476179159539752989965204275852445145316810620518922805122217429073906122669997202467425807246079033344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (380183500214332003569937373738088881202465953286487465476179159539752989965204275852445145316810620518922805122217429073906122669997202467425807246079033344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (181285619837919236931770979756397667504532791751140339601602153558613295538522851873610088976292906054936792908772196328118382773398019059861091254272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-122970569926274946262160375188733092899936548847667267528635980354556460014781234186227528569303303570835620113789760322371699741876506700375896626182047081 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 380183500214332003569937373738088881202465953286487465476179159539752989965204275852445145316810620518922805122217429073906122669997202467425807246079033344) * (181285619837919236931770979756397667504532791751140339601602153558613295538522851873610088976292906054936792908772196328118382773398019059861091254272000000000000000000000 : Int) = (318335911693883814002033664766406725362093812218978412258474596995356743454331500491636604815068830904135373373415168819695512144867843122095378566646150155377942151672963 : Int) * 380183500214332003569937373738088881202465953286487465476179159539752989965204275852445145316810620518922805122217429073906122669997202467425807246079033344 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) + ((q11EdgeS000G019082E0LogUp - q11EdgeS000G019082E0LogDown) / q11EdgeS000G019082E0LogDown)) + ((q11EdgeS000G019082E0LogK : Rat) * L2.hi)) = N3.frac (318335911693883814002033664766406725362093812218978412258474596995356743454331500491636604815068830904135373373415168819695512144867843122095378566646150155377942151672963) (181285619837919236931770979756397667504532791751140339601602153558613295538522851873610088976292906054936792908772196328118382773398019059861091254272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1268999338865434658522396858294783672531729542257982377211215074910293068769659963115270622834050342384557550361405374296828679413786133419027638779904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930732491197 : Int) * 1268999338865434658522396858294783672531729542257982377211215074910293068769659963115270622834050342384557550361405374296828679413786133419027638779904000000000000000000000 ≤ (2228351381614590091215456732604518939173328884534237584647455893404495421270539066286112229196040861133307910072167994671017724948317176168055861996485748808261009703964779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 949868460134857162319117406500734488043118686909373425429995074101642489104837568743069169444555742974071455960124027177492878585406854134167363252226895479646039262101504 rfl
  have hInt115 : (2228351381614590091215456732604518939173328884534237584647455893404495421270539066286112229196040861133307910072167994671017724948317176168055861996485748808261009703964779 : Int) * 1099511627776 < ((1930732491197 : Int)+1) * 1268999338865434658522396858294783672531729542257982377211215074910293068769659963115270622834050342384557550361405374296828679413786133419027638779904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319130878730577496203279451794049184488610855348608951781220000808650579664822394372201453389494599410486094401281347119335800828379279284860275527677104520353960737898495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) + ((q11EdgeS000G019082E0LogK : Rat) * L2.lo))) = N3.frac (1930732491197) 1099511627776 := root129_rdn_cert (1930732491197 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (181285619837919236931770979756397667504532791751140339601602153558613295538522851873610088976292906054936792908772196328118382773398019059861091254272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930732491408 : Int)-1) * 181285619837919236931770979756397667504532791751140339601602153558613295538522851873610088976292906054936792908772196328118382773398019059861091254272000000000000000000000 < (318335911693883814002033664766406725362093812218978412258474596995356743454331500491636604815068830904135373373415168819695512144867843122095378566646150155377942151672963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171113904664745503851526876879348997297946409818004844072252610123437680933882669993421054458868403001087471193910786567191652889219011037693166302612495671103429739020287 rfl
  have hInt119 : (318335911693883814002033664766406725362093812218978412258474596995356743454331500491636604815068830904135373373415168819695512144867843122095378566646150155377942151672963 : Int) * 1099511627776 ≤ (1930732491408 : Int) * 181285619837919236931770979756397667504532791751140339601602153558613295538522851873610088976292906054936792908772196328118382773398019059861091254272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10171715173173733080244102877048670206586381933135495529349543435175614604640181880189034517424503053849321714861409760926729884179008022167924951659504328896570260979712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) + ((q11EdgeS000G019082E0LogUp - q11EdgeS000G019082E0LogDown) / q11EdgeS000G019082E0LogDown)) + ((q11EdgeS000G019082E0LogK : Rat) * L2.hi))) = N3.frac (1930732491408) 1099511627776 := root129_rup_cert (1930732491408 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082E0LogPositive.lo = N3.frac (1930732491197) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G019082E0LogPositive.hi = N3.frac (120670780713) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930732491197 : Int) * 1099511627776 = (1930732491197 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) + ((q11EdgeS000G019082E0LogK : Rat) * L2.lo))) = q11EdgeS000G019082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930732491408 : Int) * 68719476736 = (120670780713 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082E0LogY * q11EdgeS000G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082E0LogY) * q11EdgeS000G019082E0LogP6) / ((1 : Rat) - (q11EdgeS000G019082E0LogY ^ 2))))) + ((q11EdgeS000G019082E0LogUp - q11EdgeS000G019082E0LogDown) / q11EdgeS000G019082E0LogDown)) + ((q11EdgeS000G019082E0LogK : Rat) * L2.hi))) = q11EdgeS000G019082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082E0LogValue : QI := ⟨((1930732491197 : Rat) / 1099511627776), ((120670780713 : Rat) / 68719476736)⟩
theorem q11EdgeS000G019082E0LogValue_exact : logI q11EdgeS000G019082E0LogArgument = q11EdgeS000G019082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082E0LogArgument q11EdgeS000G019082E0LogK q11EdgeS000G019082E0LogPositive q11EdgeS000G019082E0LogValue q11EdgeS000G019082E0LogK_exact q11EdgeS000G019082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E0LogArgument = N3.frac (565602780168873826801422536825336202319601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (565602780168873826801422536825336202319601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565602780168873826801422536825336202319600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082E0LogPositive.lo = N3.frac (1930732491197) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082E0LogPositive.hi = N3.frac (120670780713) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G019082E0LogValue.lo = N3.frac (1930732491197) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082E0LogValue.hi = N3.frac (120670780713) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930732491197 : Int) * 1099511627776 = (1930732491197 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082E0LogPositive.lo = q11EdgeS000G019082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (120670780713 : Int) * 68719476736 = (120670780713 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G019082E0LogPositive.hi = q11EdgeS000G019082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082E0AtanMagnitude : Rat := ((751989498924129139801 : Rat) / 10703909412500000000)
def q11EdgeS000G019082E0AtanReduced : Rat := ((10703909412500000000 : Rat) / 751989498924129139801)
def q11EdgeS000G019082E0AtanRatio : Rat := ((10703909412500000000 : Rat) / 751989498924129139801)
def q11EdgeS000G019082E0AtanDown : Rat := ((15650581395 : Rat) / 1099511627776)
def q11EdgeS000G019082E0AtanUp : Rat := ((3912645349 : Rat) / 274877906944)
def q11EdgeS000G019082E0AtanIndex : Nat := 0
theorem q11EdgeS000G019082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082E0AtanArgument = q11EdgeS000G019082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082E0AtanArgument = N3.frac (751989498924129139801) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (751989498924129139801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751989498924129139801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082E0AtanMagnitude = N3.frac (751989498924129139801) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751989498924129139801 : Int) * 10703909412500000000 = (751989498924129139801 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082E0AtanArgument = q11EdgeS000G019082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082E0AtanMagnitude = q11EdgeS000G019082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G019082E0AtanMagnitude = N3.frac (751989498924129139801) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (751989498924129139801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741285589511629139800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (751989498924129139801 : Int) = (10703909412500000000 : Int) * 1 * (751989498924129139801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082E0AtanMagnitude) = N3.frac (10703909412500000000) (751989498924129139801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082E0AtanReduced = N3.frac (10703909412500000000) (751989498924129139801) := rfl
  have hInt14 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 751989498924129139801 = (10703909412500000000 : Int) * 751989498924129139801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082E0AtanMagnitude) = q11EdgeS000G019082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082E0AtanIndex_exact : atIdx q11EdgeS000G019082E0AtanReduced = q11EdgeS000G019082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G019082E0AtanReduced = N3.frac (10703909412500000000) (751989498924129139801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751989498924129139801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751989498924129139800 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 751989498924129139801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666358223624129139800 rfl
  have hBridge13 : q11EdgeS000G019082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082E0AtanIndex]
theorem q11EdgeS000G019082E0AtanRatio_exact : (q11EdgeS000G019082E0AtanReduced - (q11EdgeS000G019082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082E0AtanReduced * ((q11EdgeS000G019082E0AtanIndex : Rat) / 4)) = q11EdgeS000G019082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G019082E0AtanReduced = N3.frac (10703909412500000000) (751989498924129139801) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 751989498924129139801) * (751989498924129139801 : Int) = (10703909412500000000 : Int) * 751989498924129139801 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082E0AtanReduced - ((q11EdgeS000G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (751989498924129139801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751989498924129139801 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082E0AtanReduced * ((q11EdgeS000G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082E0AtanReduced * ((q11EdgeS000G019082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (751989498924129139801 : Int) = (10703909412500000000 : Int) * 751989498924129139801 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082E0AtanReduced - ((q11EdgeS000G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082E0AtanReduced * ((q11EdgeS000G019082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (751989498924129139801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082E0AtanRatio = N3.frac (10703909412500000000) (751989498924129139801) := rfl
  have hInt35 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751989498924129139801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 751989498924129139801 = (10703909412500000000 : Int) * 751989498924129139801 := rfl
  have hBridge38 : ((q11EdgeS000G019082E0AtanReduced - ((q11EdgeS000G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082E0AtanReduced * ((q11EdgeS000G019082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082E0AtanDown_exact : rdn q11EdgeS000G019082E0AtanRatio = q11EdgeS000G019082E0AtanDown := by
  have hBridge1 : q11EdgeS000G019082E0AtanRatio = N3.frac (10703909412500000000) (751989498924129139801) := rfl
  have hInt2 : 0 < (751989498924129139801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15650581395 : Int) * 751989498924129139801 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 607374809653115397605 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((15650581395 : Int)+1) * 751989498924129139801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144614689271013742195 rfl
  have hBridge5 : (rdn q11EdgeS000G019082E0AtanRatio) = N3.frac (15650581395) 1099511627776 := root129_rdn_cert (15650581395 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15650581395 : Int) * 1099511627776 = (15650581395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082E0AtanRatio) = q11EdgeS000G019082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082E0AtanUp_exact : rup q11EdgeS000G019082E0AtanRatio = q11EdgeS000G019082E0AtanUp := by
  have hBridge1 : q11EdgeS000G019082E0AtanRatio = N3.frac (10703909412500000000) (751989498924129139801) := rfl
  have hInt2 : 0 < (751989498924129139801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15650581396 : Int)-1) * 751989498924129139801 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607374809653115397604 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (15650581396 : Int) * 751989498924129139801 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144614689271013742196 rfl
  have hBridge5 : (rup q11EdgeS000G019082E0AtanRatio) = N3.frac (15650581396) 1099511627776 := root129_rup_cert (15650581396 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082E0AtanUp = N3.frac (3912645349) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15650581396 : Int) * 274877906944 = (3912645349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082E0AtanRatio) = q11EdgeS000G019082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082E0AtanH0 : Rat := ((198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G019082E0AtanH1 : Rat := ((164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G019082E0AtanH2 : Rat := ((136027538122406378394405062754880141659776914150992384535659663600448453877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G019082E0AtanH3 : Rat := ((16073985001131016199535699576298574062660167745911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G019082E0AtanH4 : Rat := ((13295979549478907240453711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G019082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082E0AtanP1 : Rat := ((244940698001520146025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082E0AtanP2 : Rat := ((59995945537471895256853161743937323300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082E0AtanP3 : Rat := ((14695448777209553777721407111190826925340479726114584973765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082E0AtanP4 : Rat := ((3599513480935293822627884521124471688867574460336374573481710050948644544125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082E0AtanP5 : Rat := ((881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082E0AtanP6 : Rat := ((215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082E0AtanH6_exact : hsum (-q11EdgeS000G019082E0AtanDown ^ 2) 6 0 = q11EdgeS000G019082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge8 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (-244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082E0AtanH5_exact : hsum (-q11EdgeS000G019082E0AtanDown ^ 2) 5 1 = q11EdgeS000G019082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge8 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (-244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-244940698001520146025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH6)) = q11EdgeS000G019082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E0AtanDown ^ 2) 5 0 q11EdgeS000G019082E0AtanH6 q11EdgeS000G019082E0AtanH5 q11EdgeS000G019082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_41856e2eecddd986 : q11EdgeS000G019082E0AtanH4 = N3.frac (13295979549478907240453711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanH4_exact : hsum (-q11EdgeS000G019082E0AtanDown ^ 2) 4 2 = q11EdgeS000G019082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge8 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (-244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E0AtanH4 = N3.frac (13295979549478907240453711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41856e2eecddd986
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-244940698001520146025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-244940698001520146025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH5) = N3.frac (-244940698001520146025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-244940698001520146025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295979549478907240453711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH5)) = N3.frac (13295979549478907240453711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295979549478907240453711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295979549478907240453711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH5)) = q11EdgeS000G019082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E0AtanDown ^ 2) 4 1 q11EdgeS000G019082E0AtanH5 q11EdgeS000G019082E0AtanH4 q11EdgeS000G019082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80aa247add34a7f0 : q11EdgeS000G019082E0AtanH3 = N3.frac (16073985001131016199535699576298574062660167745911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanH3_exact : hsum (-q11EdgeS000G019082E0AtanDown ^ 2) 3 3 = q11EdgeS000G019082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge8 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (-244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E0AtanH3 = N3.frac (16073985001131016199535699576298574062660167745911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80aa247add34a7f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E0AtanH4 = N3.frac (13295979549478907240453711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41856e2eecddd986
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-244940698001520146025 : Int) * (13295979549478907240453711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-361858501273700100690511940077021936441460975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH4) = N3.frac (-361858501273700100690511940077021936441460975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-361858501273700100690511940077021936441460975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073985001131016199535699576298574062660167745911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH4)) = N3.frac (16073985001131016199535699576298574062660167745911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073985001131016199535699576298574062660167745911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073985001131016199535699576298574062660167745911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH4)) = q11EdgeS000G019082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E0AtanDown ^ 2) 3 2 q11EdgeS000G019082E0AtanH4 q11EdgeS000G019082E0AtanH3 q11EdgeS000G019082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1fc1562c3d53230 : q11EdgeS000G019082E0AtanH2 = N3.frac (136027538122406378394405062754880141659776914150992384535659663600448453877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanH2_exact : hsum (-q11EdgeS000G019082E0AtanDown ^ 2) 2 4 = q11EdgeS000G019082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge8 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (-244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E0AtanH2 = N3.frac (136027538122406378394405062754880141659776914150992384535659663600448453877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1fc1562c3d53230
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E0AtanH3 = N3.frac (16073985001131016199535699576298574062660167745911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80aa247add34a7f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-244940698001520146025 : Int) * (16073985001131016199535699576298574062660167745911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-3937173105842996701768960464916811787869181686055047940802779816653775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH3) = N3.frac (-3937173105842996701768960464916811787869181686055047940802779816653775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-3937173105842996701768960464916811787869181686055047940802779816653775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136027538122406378394405062754880141659776914150992384535659663600448453877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH3)) = N3.frac (136027538122406378394405062754880141659776914150992384535659663600448453877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136027538122406378394405062754880141659776914150992384535659663600448453877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136027538122406378394405062754880141659776914150992384535659663600448453877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH3)) = q11EdgeS000G019082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E0AtanDown ^ 2) 2 3 q11EdgeS000G019082E0AtanH3 q11EdgeS000G019082E0AtanH2 q11EdgeS000G019082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad5059ddceeb8b1a : q11EdgeS000G019082E0AtanH1 = N3.frac (164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanH1_exact : hsum (-q11EdgeS000G019082E0AtanDown ^ 2) 1 5 = q11EdgeS000G019082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge8 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (-244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E0AtanH1 = N3.frac (164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad5059ddceeb8b1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E0AtanH2 = N3.frac (136027538122406378394405062754880141659776914150992384535659663600448453877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1fc1562c3d53230
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-244940698001520146025 : Int) * (136027538122406378394405062754880141659776914150992384535659663600448453877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-6663736027026121896989001477093009108574268494625139767856456243179238382805649010275703477785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH2) = N3.frac (-6663736027026121896989001477093009108574268494625139767856456243179238382805649010275703477785) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-6663736027026121896989001477093009108574268494625139767856456243179238382805649010275703477785 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH2)) = N3.frac (164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH2)) = q11EdgeS000G019082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E0AtanDown ^ 2) 1 4 q11EdgeS000G019082E0AtanH2 q11EdgeS000G019082E0AtanH1 q11EdgeS000G019082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_89070767c8d3fb6b : q11EdgeS000G019082E0AtanH0 = N3.frac (198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanH0_exact : hsum (-q11EdgeS000G019082E0AtanDown ^ 2) 0 6 = q11EdgeS000G019082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge8 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (-244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E0AtanH0 = N3.frac (198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89070767c8d3fb6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E0AtanH1 = N3.frac (164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad5059ddceeb8b1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-244940698001520146025 : Int) * (164451010557828997978725704370624233797082525415978387866618634433581381169960905404737253583682997 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-13426915104363331226518793320996481145345637898255930778190786745256535563633139221882613773048909016038852904249878975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH1) = N3.frac (-13426915104363331226518793320996481145345637898255930778190786745256535563633139221882613773048909016038852904249878975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-13426915104363331226518793320996481145345637898255930778190786745256535563633139221882613773048909016038852904249878975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH1)) = N3.frac (198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082E0AtanDown ^ 2)) * q11EdgeS000G019082E0AtanH1)) = q11EdgeS000G019082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E0AtanDown ^ 2) 0 5 q11EdgeS000G019082E0AtanH1 q11EdgeS000G019082E0AtanH0 q11EdgeS000G019082E0AtanH1_exact hBridge33
theorem q11EdgeS000G019082E0AtanP0_exact : (q11EdgeS000G019082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a642214bb8d495c : q11EdgeS000G019082E0AtanP1 = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanP1_exact : (q11EdgeS000G019082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G019082E0AtanP1 = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a642214bb8d495c
  have hBridge2 : q11EdgeS000G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge10 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (244940698001520146025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E0AtanP0 * (q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244940698001520146025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (244940698001520146025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E0AtanP0 * (q11EdgeS000G019082E0AtanDown ^ 2)) = q11EdgeS000G019082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0AtanDown ^ 2) 0 q11EdgeS000G019082E0AtanP0 q11EdgeS000G019082E0AtanP1 q11EdgeS000G019082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_65919de9dd1a144e : q11EdgeS000G019082E0AtanP2 = N3.frac (59995945537471895256853161743937323300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanP2_exact : (q11EdgeS000G019082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G019082E0AtanP2 = N3.frac (59995945537471895256853161743937323300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65919de9dd1a144e
  have hBridge2 : q11EdgeS000G019082E0AtanP1 = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a642214bb8d495c
  have hBridge3 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge10 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244940698001520146025 : Int) * (244940698001520146025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59995945537471895256853161743937323300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E0AtanP1 * (q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (59995945537471895256853161743937323300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59995945537471895256853161743937323300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59995945537471895256853161743937323300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E0AtanP1 * (q11EdgeS000G019082E0AtanDown ^ 2)) = q11EdgeS000G019082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0AtanDown ^ 2) 1 q11EdgeS000G019082E0AtanP1 q11EdgeS000G019082E0AtanP2 q11EdgeS000G019082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2759af92903ce911 : q11EdgeS000G019082E0AtanP3 = N3.frac (14695448777209553777721407111190826925340479726114584973765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanP3_exact : (q11EdgeS000G019082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G019082E0AtanP3 = N3.frac (14695448777209553777721407111190826925340479726114584973765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2759af92903ce911
  have hBridge2 : q11EdgeS000G019082E0AtanP2 = N3.frac (59995945537471895256853161743937323300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65919de9dd1a144e
  have hBridge3 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge10 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59995945537471895256853161743937323300625 : Int) * (244940698001520146025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14695448777209553777721407111190826925340479726114584973765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E0AtanP2 * (q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (14695448777209553777721407111190826925340479726114584973765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14695448777209553777721407111190826925340479726114584973765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14695448777209553777721407111190826925340479726114584973765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E0AtanP2 * (q11EdgeS000G019082E0AtanDown ^ 2)) = q11EdgeS000G019082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0AtanDown ^ 2) 2 q11EdgeS000G019082E0AtanP2 q11EdgeS000G019082E0AtanP3 q11EdgeS000G019082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1fcedd6d62634634 : q11EdgeS000G019082E0AtanP4 = N3.frac (3599513480935293822627884521124471688867574460336374573481710050948644544125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanP4_exact : (q11EdgeS000G019082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G019082E0AtanP4 = N3.frac (3599513480935293822627884521124471688867574460336374573481710050948644544125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1fcedd6d62634634
  have hBridge2 : q11EdgeS000G019082E0AtanP3 = N3.frac (14695448777209553777721407111190826925340479726114584973765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2759af92903ce911
  have hBridge3 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge10 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14695448777209553777721407111190826925340479726114584973765625 : Int) * (244940698001520146025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3599513480935293822627884521124471688867574460336374573481710050948644544125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E0AtanP3 * (q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (3599513480935293822627884521124471688867574460336374573481710050948644544125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3599513480935293822627884521124471688867574460336374573481710050948644544125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3599513480935293822627884521124471688867574460336374573481710050948644544125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E0AtanP3 * (q11EdgeS000G019082E0AtanDown ^ 2)) = q11EdgeS000G019082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0AtanDown ^ 2) 3 q11EdgeS000G019082E0AtanP3 q11EdgeS000G019082E0AtanP4 q11EdgeS000G019082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c1c33736be1695bf : q11EdgeS000G019082E0AtanP5 = N3.frac (881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanP5_exact : (q11EdgeS000G019082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G019082E0AtanP5 = N3.frac (881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c1c33736be1695bf
  have hBridge2 : q11EdgeS000G019082E0AtanP4 = N3.frac (3599513480935293822627884521124471688867574460336374573481710050948644544125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1fcedd6d62634634
  have hBridge3 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge10 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3599513480935293822627884521124471688867574460336374573481710050948644544125390625 : Int) * (244940698001520146025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E0AtanP4 * (q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E0AtanP4 * (q11EdgeS000G019082E0AtanDown ^ 2)) = q11EdgeS000G019082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0AtanDown ^ 2) 4 q11EdgeS000G019082E0AtanP4 q11EdgeS000G019082E0AtanP5 q11EdgeS000G019082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49e38cbb94b453f7 : q11EdgeS000G019082E0AtanP6 = N3.frac (215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanP6_exact : (q11EdgeS000G019082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G019082E0AtanP6 = N3.frac (215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49e38cbb94b453f7
  have hBridge2 : q11EdgeS000G019082E0AtanP5 = N3.frac (881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c1c33736be1695bf
  have hBridge3 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15650581395 : Int) * (15650581395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (244940698001520146025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E0AtanDown ^ 2) = (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanDown) := pow_two q11EdgeS000G019082E0AtanDown
  have hBridge10 : (q11EdgeS000G019082E0AtanDown ^ 2) = N3.frac (244940698001520146025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (881667344486172347859539929054298674061408912049821982885334210083765848736117108693046399660166015625 : Int) * (244940698001520146025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E0AtanP5 * (q11EdgeS000G019082E0AtanDown ^ 2)) = N3.frac (215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E0AtanP5 * (q11EdgeS000G019082E0AtanDown ^ 2)) = q11EdgeS000G019082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E0AtanDown ^ 2) 5 q11EdgeS000G019082E0AtanP5 q11EdgeS000G019082E0AtanP6 q11EdgeS000G019082E0AtanP5_exact hBridge19
def q11EdgeS000G019082E0AtanSeries : QI := ⟨((48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Rat) / (1001 * 2 ^ 520)), ((48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G019082E0AtanShifted : QI := ⟨((48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Rat) / (1001 * 2 ^ 520)), ((48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G019082E0AtanPositive : QI := ⟨((510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673 : Rat) / (95462799072265625 * 2 ^ 520)), ((510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G019082E0AtanValue : QI := ⟨((1711459301643 : Rat) / 1099511627776), ((1711459301645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2f8989ed207dce77 : q11EdgeS000G019082E0AtanSeries.lo = N3.frac (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df61429a110551c8 : q11EdgeS000G019082E0AtanSeries.hi = N3.frac (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanSeries_exact : atser q11EdgeS000G019082E0AtanRatio = q11EdgeS000G019082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082E0AtanRatio q11EdgeS000G019082E0AtanDown q11EdgeS000G019082E0AtanUp q11EdgeS000G019082E0AtanH0 q11EdgeS000G019082E0AtanP6 q11EdgeS000G019082E0AtanSeries
    q11EdgeS000G019082E0AtanDown_exact q11EdgeS000G019082E0AtanUp_exact q11EdgeS000G019082E0AtanH0_exact q11EdgeS000G019082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E0AtanDown = N3.frac (15650581395) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082E0AtanUp = N3.frac (3912645349) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G019082E0AtanH0 = N3.frac (198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89070767c8d3fb6b
  have hBridge7 : q11EdgeS000G019082E0AtanP6 = N3.frac (215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49e38cbb94b453f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15650581395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15650581395 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (15650581395 : Int) * (198819813697587598072279257450910917842242000409951954557182579666884610359733138847260809588797564111548505388997307110977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (3111645677212830618772751611905641536584166196703576432836527144952649580507863720007891773263072757305520743081098492376157836472915 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanH0) = N3.frac (3111645677212830618772751611905641536584166196703576432836527144952649580507863720007891773263072757305520743081098492376157836472915) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15650581395 : Int) * (215956214763589769342107476743493994006556667919441228627229926870437004288242293985003612575862254092650368969492431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3379840316913662367477928665612122289893257294953200251549266083865671954833100063493817947987577819985196470833823573228074951171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanP6) = N3.frac (3379840316913662367477928665612122289893257294953200251549266083865671954833100063493817947987577819985196470833823573228074951171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3379840316913662367477928665612122289893257294953200251549266083865671954833100063493817947987577819985196470833823573228074951171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3379840316913662367477928665612122289893257294953200251549266083865671954833100063493817947987577819985196470833823573228074951171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanP6) / (13 : Rat)) = N3.frac (3379840316913662367477928665612122289893257294953200251549266083865671954833100063493817947987577819985196470833823573228074951171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3111645677212830618772751611905641536584166196703576432836527144952649580507863720007891773263072757305520743081098492376157836472915 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3379840316913662367477928665612122289893257294953200251549266083865671954833100063493817947987577819985196470833823573228074951171875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanH0) - ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanP6) / (13 : Rat))) = N3.frac (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3111645677212830618772751611905641536584166196703576432836527144952649580507863720007891773263072757305520743081098492376157836472915 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3379840316913662367477928665612122289893257294953200251549266083865671954833100063493817947987577819985196470833823573228074951171875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (48902734408772908399729600613895664537040502019851710437331794815056525643933256641560513522331621648763851459347906078090000720456916059019749491738234133895 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanH0) + ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanP6) / (13 : Rat))) = N3.frac (48902734408772908399729600613895664537040502019851710437331794815056525643933256641560513522331621648763851459347906078090000720456916059019749491738234133895) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3912645349 : Int) * 1099511627776 - (15650581395 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082E0AtanUp - q11EdgeS000G019082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((48902734408772908399729600613895664537040502019851710437331794815056525643933256641560513522331621648763851459347906078090000720456916059019749491738234133895 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanH0) + ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G019082E0AtanUp - q11EdgeS000G019082E0AtanDown)) = N3.frac (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082E0AtanSeries.lo = N3.frac (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f8989ed207dce77
  have hBridge52 : q11EdgeS000G019082E0AtanSeries.hi = N3.frac (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df61429a110551c8
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanH0) - ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanP6) / (13 : Rat))) = q11EdgeS000G019082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanH0) + ((q11EdgeS000G019082E0AtanDown * q11EdgeS000G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G019082E0AtanUp - q11EdgeS000G019082E0AtanDown)) = q11EdgeS000G019082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2f88281cb519d81f : q11EdgeS000G019082E0AtanShifted.lo = N3.frac (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edd2dc50b7a7d2b6 : q11EdgeS000G019082E0AtanShifted.hi = N3.frac (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanShifted_exact : atanS q11EdgeS000G019082E0AtanReduced = q11EdgeS000G019082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082E0AtanReduced q11EdgeS000G019082E0AtanRatio q11EdgeS000G019082E0AtanIndex q11EdgeS000G019082E0AtanSeries q11EdgeS000G019082E0AtanShifted
    q11EdgeS000G019082E0AtanIndex_exact q11EdgeS000G019082E0AtanRatio_exact q11EdgeS000G019082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E0AtanSeries.lo = N3.frac (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f8989ed207dce77
  have hBridge5 : q11EdgeS000G019082E0AtanSeries.hi = N3.frac (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df61429a110551c8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082E0AtanSeries.lo) = N3.frac (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082E0AtanSeries.hi) = N3.frac (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082E0AtanShifted.lo = N3.frac (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f88281cb519d81f
  have hBridge17 : q11EdgeS000G019082E0AtanShifted.hi = N3.frac (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd2dc50b7a7d2b6
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082E0AtanSeries.lo) = q11EdgeS000G019082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082E0AtanSeries.hi) = q11EdgeS000G019082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ece52b265a716ab7 : q11EdgeS000G019082E0AtanPositive.lo = N3.frac (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_515e46efab2d2e0b : q11EdgeS000G019082E0AtanPositive.hi = N3.frac (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E0AtanPositive_exact : atanP q11EdgeS000G019082E0AtanMagnitude = q11EdgeS000G019082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082E0AtanMagnitude q11EdgeS000G019082E0AtanReduced q11EdgeS000G019082E0AtanShifted q11EdgeS000G019082E0AtanPositive
    q11EdgeS000G019082E0AtanReduced_exact q11EdgeS000G019082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E0AtanMagnitude = N3.frac (751989498924129139801) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (751989498924129139801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741285589511629139800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082E0AtanShifted.lo = N3.frac (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f88281cb519d81f
  have hBridge24 : q11EdgeS000G019082E0AtanShifted.hi = N3.frac (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd2dc50b7a7d2b6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (48902734411897778698595908837508643364063461491906057178139430937066541760518253752119098908072048057930406922478892836142528749975259482674717065329830600071 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082E0AtanShifted.hi) = N3.frac (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (48902734408772908399729080118486859833035910418837206170499151253433102851094518054583598208850577351354073411383915991105723000200407650189472368195753665145 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082E0AtanShifted.lo) = N3.frac (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082E0AtanPositive.lo = N3.frac (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ece52b265a716ab7
  have hBridge46 : q11EdgeS000G019082E0AtanPositive.hi = N3.frac (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_515e46efab2d2e0b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082E0AtanShifted.hi) = q11EdgeS000G019082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082E0AtanShifted.lo) = q11EdgeS000G019082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082E0AtanValue_exact : atanI q11EdgeS000G019082E0AtanArgument = q11EdgeS000G019082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082E0AtanArgument q11EdgeS000G019082E0AtanMagnitude q11EdgeS000G019082E0AtanPositive q11EdgeS000G019082E0AtanValue
    q11EdgeS000G019082E0AtanMagnitude_exact q11EdgeS000G019082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E0AtanArgument = N3.frac (751989498924129139801) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (751989498924129139801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751989498924129139801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082E0AtanPositive.lo = N3.frac (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ece52b265a716ab7
  have hBridge10 : q11EdgeS000G019082E0AtanPositive.hi = N3.frac (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_515e46efab2d2e0b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1711459301643 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153173026761730877568234221841177385677446831953729982730394348035669324484024332434608948723328525995693678491464063447679628111406232666958263691179882488901416527748661248 rfl
  have hInt13 : (510033449118055852777685673229721899185921380055489149412835689158042627274069162542580194370037351464415800483414751446229280481444790607061661996041698582328782467165093673 : Int) * 1099511627776 < ((1711459301643 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 174493373088672923620086066811265289459439036855180802696883117910753668536083590509206387518494480135110078589704699660343019268836895177679921920516655111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G019082E0AtanPositive.lo) = N3.frac (1711459301643) 1099511627776 := root129_rdn_cert (1711459301643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1711459301645 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153173028563150538802708333649148868417452450854987314425765985771579171015594694910342642519147959353880464639254995544910250648500488905146181286658891967319828135344603135 rfl
  have hInt17 : (510033449118353863633937006930235608668378517909375757301425266024406349188020405037558843749355026575901571568376668071144164073004394553721049820300824085493738226766545111 : Int) * 1099511627776 ≤ (1711459301645 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 174493371287253262385611955003293806719433417953923471001511480174843822004513228033472693722675046776923292441913767563112396731742638939492004325037645632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G019082E0AtanPositive.hi) = N3.frac (1711459301645) 1099511627776 := root129_rup_cert (1711459301645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082E0AtanValue.lo = N3.frac (1711459301643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G019082E0AtanValue.hi = N3.frac (1711459301645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711459301643 : Int) * 1099511627776 = (1711459301643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082E0AtanPositive.lo) = q11EdgeS000G019082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711459301645 : Int) * 1099511627776 = (1711459301645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082E0AtanPositive.hi) = q11EdgeS000G019082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082E0 : EV := ⟨⟨((-264122072257 : Rat) / 1099511627776), ((-264122072003 : Rat) / 1099511627776)⟩, ⟨((1930732491197 : Rat) / 2199023255552), ((120670780713 : Rat) / 137438953472)⟩, ⟨((1711459301643 : Rat) / 1099511627776), ((1711459301645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G019082E0AtU_exact : edge q11EdgeS000G019082E0U q11EdgeS000G019082Y = q11EdgeS000G019082E0 := by
  refine q11Edge082_exact q11EdgeS000G019082E0U q11EdgeS000G019082Y q11EdgeS000G019082E0LogArgument q11EdgeS000G019082E0AtanArgument q11EdgeS000G019082E0LogValue q11EdgeS000G019082E0AtanValue q11EdgeS000G019082E0
    q11EdgeS000G019082E0LogArgument_exact q11EdgeS000G019082E0AtanArgument_exact q11EdgeS000G019082E0LogValue_exact q11EdgeS000G019082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E0U = N3.frac (751989498924129139801) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (751989498924129139801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751989498924129139801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082E0LogValue.lo = N3.frac (1930732491197) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082E0LogValue.hi = N3.frac (120670780713) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930732491197 : Int) * (2199023255552 : Int) = (1930732491197 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.lo) = N3.frac (1930732491197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (120670780713 : Int) * (137438953472 : Int) = (120670780713 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.hi) = N3.frac (120670780713) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082E0AtanValue.lo = N3.frac (1711459301643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G019082E0AtanValue.hi = N3.frac (1711459301645) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930732491197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268290764355 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268290764355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751989498924129139801 : Int) * (-268290764355 : Int) * (137469701954088332288063438848000 : Int) = (-40350367490657611413987788518671 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.lo) - (1 : Rat))) = N3.frac (-40350367490657611413987788518671) (137469701954088332288063438848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (165228007156356168615460864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (1711459301643 : Int) * (165228007156356168615460864 : Int) = (8807358330753454045546875 : Int) * 62513982790773449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082E0AtanValue.lo) = N3.frac (8807358330753454045546875) (165228007156356168615460864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (165228007156356168615460864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-40350367490657611413987788518671 : Int) * 165228007156356168615460864 + (8807358330753454045546875 : Int) * 137469701954088332288063438848000) * (137469701954088332288063438848000 : Int) = (-33022645359470737648092788518671 : Int) * 137469701954088332288063438848000 * 165228007156356168615460864 := rfl
  have hBridge57 : ((q11EdgeS000G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E0AtanValue.lo)) = N3.frac (-33022645359470737648092788518671) (137469701954088332288063438848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((120670780713 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-16768172759 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.hi) - (1 : Rat)) = N3.frac (-16768172759) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3304560143127123372309217280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751989498924129139801 : Int) * (-16768172759 : Int) * (3304560143127123372309217280000 : Int) = (-969960756224126311523786990843 : Int) * 312569913953867245000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.hi) - (1 : Rat))) = N3.frac (-969960756224126311523786990843) (3304560143127123372309217280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (1711459301645 : Int) * (2147964093032630192000991232 : Int) = (114495658299928701459765625 : Int) * 62513982790773449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082E0AtanValue.hi) = N3.frac (114495658299928701459765625) (2147964093032630192000991232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3304560143127123372309217280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42959281860652603840019824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-969960756224126311523786990843 : Int) * 2147964093032630192000991232 + (114495658299928701459765625 : Int) * 3304560143127123372309217280000) * (42959281860652603840019824640000 : Int) = (-10319576664915068020613918380959 : Int) * 3304560143127123372309217280000 * 2147964093032630192000991232 := rfl
  have hBridge77 : ((q11EdgeS000G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E0AtanValue.hi)) = N3.frac (-10319576664915068020613918380959) (42959281860652603840019824640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137469701954088332288063438848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-264122072257 : Int) * 137469701954088332288063438848000 ≤ (-33022645359470737648092788518671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4729187854569967960481861730304 rfl
  have hInt80 : (-33022645359470737648092788518671 : Int) * 1099511627776 < ((-264122072257 : Int)+1) * 137469701954088332288063438848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132740514099518364327581577117695 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E0AtanValue.lo))) = N3.frac (-264122072257) 1099511627776 := root129_rdn_cert (-264122072257 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42959281860652603840019824640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-264122072003 : Int)-1) * 42959281860652603840019824640000 < (-10319576664915068020613918380959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39426377728831298463696804642815 rfl
  have hInt84 : (-10319576664915068020613918380959 : Int) * 1099511627776 ≤ (-264122072003 : Int) * 42959281860652603840019824640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3532904131821305376323019997184 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E0AtanValue.hi))) = N3.frac (-264122072003) 1099511627776 := root129_rup_cert (-264122072003 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082E0.g.lo = N3.frac (-264122072257) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-264122072257 : Int) * 1099511627776 = (-264122072257 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E0AtanValue.lo))) = q11EdgeS000G019082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082E0.g.hi = N3.frac (-264122072003) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-264122072003 : Int) * 1099511627776 = (-264122072003 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E0AtanValue.hi))) = q11EdgeS000G019082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082E0.l.lo = N3.frac (1930732491197) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930732491197 : Int) * 2199023255552 = (1930732491197 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.lo) = q11EdgeS000G019082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082E0.l.hi = N3.frac (120670780713) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (120670780713 : Int) * 137438953472 = (120670780713 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E0LogValue.hi) = q11EdgeS000G019082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082E0.a.lo = N3.frac (1711459301643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711459301643 : Int) * 1099511627776 = (1711459301643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G019082E0AtanValue.lo = q11EdgeS000G019082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082E0.a.hi = N3.frac (1711459301645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711459301645 : Int) * 1099511627776 = (1711459301645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G019082E0AtanValue.hi = q11EdgeS000G019082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082E0_exact : edge (q11EdgeS000G019082X) q11EdgeS000G019082Y = q11EdgeS000G019082E0 := by
  rw [q11EdgeS000G019082E0U_exact]
  exact q11EdgeS000G019082E0AtU_exact

end Li2Lean.P0.Q11Data
end
