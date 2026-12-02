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
def q11EdgeS000G019082P04U : Rat := ((517562063458728706051 : Rat) / 312569913953867245000)
def q11EdgeS000G019082P04LogArgument : Rat := ((267985063208368126227740562181224764014601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082P04AtanArgument : Rat := ((517562063458728706051 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082P04U_exact : q11EdgeS000G019082X - pinnedEdge 4 = q11EdgeS000G019082P04U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (24 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (517562063458728706051 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 4) = N3.frac (517562063458728706051) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P04U = N3.frac (517562063458728706051) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517562063458728706051 : Int) * 312569913953867245000 = (517562063458728706051 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 4) = q11EdgeS000G019082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P04LogArgument_exact : q11EdgeS000G019082P04U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P04LogArgument := by
  have hBridge1 : q11EdgeS000G019082P04U = N3.frac (517562063458728706051) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517562063458728706051 : Int) * (517562063458728706051 : Int) * (97699951109127973476262091083890025000000 : Int) = (267870489531657120132584312181224764014601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082P04U * q11EdgeS000G019082P04U) = N3.frac (267870489531657120132584312181224764014601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04U ^ 2) = (q11EdgeS000G019082P04U * q11EdgeS000G019082P04U) := pow_two q11EdgeS000G019082P04U
  have hBridge8 : (q11EdgeS000G019082P04U ^ 2) = N3.frac (267870489531657120132584312181224764014601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((267870489531657120132584312181224764014601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (267985063208368126227740562181224764014601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P04U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (267985063208368126227740562181224764014601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P04LogArgument = N3.frac (267985063208368126227740562181224764014601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267985063208368126227740562181224764014601 : Int) * 97699951109127973476262091083890025000000 = (267985063208368126227740562181224764014601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082P04U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P04AtanArgument_exact : q11EdgeS000G019082P04U / q11EdgeS000G019082Y = q11EdgeS000G019082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P04U = N3.frac (517562063458728706051) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (517562063458728706051 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (517562063458728706051 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P04U / q11EdgeS000G019082Y) = N3.frac (517562063458728706051) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P04AtanArgument = N3.frac (517562063458728706051) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517562063458728706051 : Int) * 10703909412500000000 = (517562063458728706051 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082P04U / q11EdgeS000G019082Y) = q11EdgeS000G019082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P04LogK : Int := 2
def q11EdgeS000G019082P04LogDown : Rat := ((47123343225 : Rat) / 68719476736)
def q11EdgeS000G019082P04LogUp : Rat := ((753973491601 : Rat) / 1099511627776)
def q11EdgeS000G019082P04LogY : Rat := ((-21596133511 : Rat) / 115842819961)
theorem q11EdgeS000G019082P04LogK_exact : logRed q11EdgeS000G019082P04LogArgument = q11EdgeS000G019082P04LogK := by
  have hBridge1 : q11EdgeS000G019082P04LogArgument = N3.frac (267985063208368126227740562181224764014601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (23746646335707158053940642479029088145401 : Int) * 267985063208368126227740562181224764014601 + (-65135616210832370873806071929859294147055 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P04LogArgument.num = (267985063208368126227740562181224764014601 : Int) ∧ q11EdgeS000G019082P04LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (23746646335707158053940642479029088145401) (-65135616210832370873806071929859294147055) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 267985063208368126227740562181224764014601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (267985063208368126227740562181224764014601 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 267985063208368126227740562181224764014601 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195399902218255946952524182167780050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (267985063208368126227740562181224764014601 : Int) * 1 * (195399902218255946952524182167780050000000 : Int) = (267985063208368126227740562181224764014601 : Int) * 97699951109127973476262091083890025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P04LogArgument / pow2z (1 : Int)) = N3.frac (267985063208368126227740562181224764014601) (195399902218255946952524182167780050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195399902218255946952524182167780050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195399902218255946952524182167780049999999 rfl
  have hInt41 : (4 : Int) * 195399902218255946952524182167780050000000 < (267985063208368126227740562181224764014601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22355580752080590873124957872554092043802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G019082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 267985063208368126227740562181224764014601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G019082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G019082P04LogDown_exact : rdn (q11EdgeS000G019082P04LogArgument / pow2z q11EdgeS000G019082P04LogK) = q11EdgeS000G019082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogArgument = N3.frac (267985063208368126227740562181224764014601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390799804436511893905048364335560100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267985063208368126227740562181224764014601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (267985063208368126227740562181224764014601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P04LogArgument / pow2z q11EdgeS000G019082P04LogK) = N3.frac (267985063208368126227740562181224764014601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390799804436511893905048364335560100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753973491600 : Int) * 390799804436511893905048364335560100000000 ≤ (267985063208368126227740562181224764014601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293044360779989885548622748370254141157376 rfl
  have hInt18 : (267985063208368126227740562181224764014601 : Int) * 1099511627776 < ((753973491600 : Int)+1) * 390799804436511893905048364335560100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97755443656522008356425615965305958842623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P04LogArgument / pow2z q11EdgeS000G019082P04LogK)) = N3.frac (753973491600) 1099511627776 := root129_rdn_cert (753973491600 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P04LogDown = N3.frac (47123343225) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753973491600 : Int) * 68719476736 = (47123343225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P04LogArgument / pow2z q11EdgeS000G019082P04LogK)) = q11EdgeS000G019082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P04LogUp_exact : rup (q11EdgeS000G019082P04LogArgument / pow2z q11EdgeS000G019082P04LogK) = q11EdgeS000G019082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogArgument = N3.frac (267985063208368126227740562181224764014601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390799804436511893905048364335560100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267985063208368126227740562181224764014601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (267985063208368126227740562181224764014601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P04LogArgument / pow2z q11EdgeS000G019082P04LogK) = N3.frac (267985063208368126227740562181224764014601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390799804436511893905048364335560100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753973491601 : Int)-1) * 390799804436511893905048364335560100000000 < (267985063208368126227740562181224764014601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293044360779989885548622748370254141157375 rfl
  have hInt18 : (267985063208368126227740562181224764014601 : Int) * 1099511627776 ≤ (753973491601 : Int) * 390799804436511893905048364335560100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97755443656522008356425615965305958842624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P04LogArgument / pow2z q11EdgeS000G019082P04LogK)) = N3.frac (753973491601) 1099511627776 := root129_rup_cert (753973491601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P04LogUp = N3.frac (753973491601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753973491601 : Int) * 1099511627776 = (753973491601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P04LogArgument / pow2z q11EdgeS000G019082P04LogK)) = q11EdgeS000G019082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P04LogY_exact : logCoordinate q11EdgeS000G019082P04LogDown = q11EdgeS000G019082P04LogY := by
  have hBridge1 : q11EdgeS000G019082P04LogDown = N3.frac (47123343225) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((47123343225 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-21596133511 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P04LogDown - (1 : Rat)) = N3.frac (-21596133511) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((47123343225 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115842819961 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P04LogDown + (1 : Rat)) = N3.frac (115842819961) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21596133511 : Int) * 68719476736 * (115842819961 : Int) = (-21596133511 : Int) * 68719476736 * (115842819961 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P04LogDown - (1 : Rat)) / (q11EdgeS000G019082P04LogDown + (1 : Rat))) = N3.frac (-21596133511) (115842819961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P04LogDown = ((q11EdgeS000G019082P04LogDown - (1 : Rat)) / (q11EdgeS000G019082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P04LogDown = N3.frac (-21596133511) (115842819961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt23 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21596133511 : Int) * 115842819961 = (-21596133511 : Int) * 115842819961 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P04LogDown = q11EdgeS000G019082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P04LogH0 : Rat := ((1525819417147745242033916287530242837458447735495099728985381496035472581920698642912565104551799842897146603956908 : Rat) / 1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465)
def q11EdgeS000G019082P04LogH1 : Rat := ((38258186569999539754608005195984522860655714389552749288516624441225214205451886289231080483 : Rat) / 112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665)
def q11EdgeS000G019082P04LogH2 : Rat := ((1717473118330961580050413851962021081627952632591232873129297627196768 : Rat) / 8373710940194098109549075100402636157022854876511569827056681914931865)
def q11EdgeS000G019082P04LogH3 : Rat := ((18324002240190314894867625538569890618453005199 : Rat) / 124798601501096397232328219237938821640687454613)
def q11EdgeS000G019082P04LogH4 : Rat := ((151812685145307695140820 : Rat) / 1328536334715149344110579)
def q11EdgeS000G019082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P04LogP1 : Rat := ((466392982624937187121 : Rat) / 13419558936516660041521)
def q11EdgeS000G019082P04LogP2 : Rat := ((217522414241784960918656857490707768268641 : Rat) / 180084562050644151850401470761816481443993441)
def q11EdgeS000G019082P04LogP3 : Rat := ((101450927566003202617635874658506565943036724174690006813372561 : Rat) / 2416655393995410709826572900549101344018139935501174553263111663761)
def q11EdgeS000G019082P04LogP4 : Rat := ((47316000697574692794303761884501896572858159698495828325822259281864275078743986881 : Rat) / 32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481)
def q11EdgeS000G019082P04LogP5 : Rat := ((22067850691225469521826846440798679531000086693245338644730899517138135178261086412608517081105066159601 : Rat) / 435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601)
def q11EdgeS000G019082P04LogP6 : Rat := ((10292290704002428501415597438543168936060229113875526446199767136723621663940692996838109930883607114316479784225654987698721 : Rat) / 5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121)
theorem q11EdgeS000G019082P04LogH6_exact : hsum (q11EdgeS000G019082P04LogY ^ 2) 6 0 = q11EdgeS000G019082P04LogH6 := by
  have hBridge1 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt2 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge6 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge8 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P04LogH5_exact : hsum (q11EdgeS000G019082P04LogY ^ 2) 5 1 = q11EdgeS000G019082P04LogH5 := by
  have hBridge1 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt2 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge6 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge8 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (466392982624937187121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13419558936516660041521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH6)) = q11EdgeS000G019082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 5 0 q11EdgeS000G019082P04LogH6 q11EdgeS000G019082P04LogH5 q11EdgeS000G019082P04LogH6_exact hBridge32
theorem q11EdgeS000G019082P04LogH4_exact : hsum (q11EdgeS000G019082P04LogY ^ 2) 4 2 = q11EdgeS000G019082P04LogH4 := by
  have hBridge1 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt2 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge6 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge8 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogH4 = N3.frac (151812685145307695140820) (1328536334715149344110579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147615148301683260456731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (466392982624937187121 : Int) * (1 : Int) * (147615148301683260456731 : Int) = (466392982624937187121 : Int) * 13419558936516660041521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH5) = N3.frac (466392982624937187121) (147615148301683260456731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147615148301683260456731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1328536334715149344110579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147615148301683260456731 + (466392982624937187121 : Int) * 9) * (1328536334715149344110579 : Int) = (151812685145307695140820 : Int) * 9 * 147615148301683260456731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH5)) = N3.frac (151812685145307695140820) (1328536334715149344110579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1328536334715149344110579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1328536334715149344110579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151812685145307695140820 : Int) * 1328536334715149344110579 = (151812685145307695140820 : Int) * 1328536334715149344110579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH5)) = q11EdgeS000G019082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 4 1 q11EdgeS000G019082P04LogH5 q11EdgeS000G019082P04LogH4 q11EdgeS000G019082P04LogH5_exact hBridge32
theorem q11EdgeS000G019082P04LogH3_exact : hsum (q11EdgeS000G019082P04LogY ^ 2) 3 3 = q11EdgeS000G019082P04LogH3 := by
  have hBridge1 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt2 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge6 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge8 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogH3 = N3.frac (18324002240190314894867625538569890618453005199) (124798601501096397232328219237938821640687454613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P04LogH4 = N3.frac (151812685145307695140820) (1328536334715149344110579) := rfl
  have hInt19 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1328536334715149344110579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17828371643013771033189745605419831662955350659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (466392982624937187121 : Int) * (151812685145307695140820 : Int) * (17828371643013771033189745605419831662955350659 : Int) = (70804371025220551668268561878579850785379220 : Int) * 13419558936516660041521 * 1328536334715149344110579 := rfl
  have hBridge23 : ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH4) = N3.frac (70804371025220551668268561878579850785379220) (17828371643013771033189745605419831662955350659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17828371643013771033189745605419831662955350659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124798601501096397232328219237938821640687454613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17828371643013771033189745605419831662955350659 + (70804371025220551668268561878579850785379220 : Int) * 7) * (124798601501096397232328219237938821640687454613 : Int) = (18324002240190314894867625538569890618453005199 : Int) * 7 * 17828371643013771033189745605419831662955350659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH4)) = N3.frac (18324002240190314894867625538569890618453005199) (124798601501096397232328219237938821640687454613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124798601501096397232328219237938821640687454613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124798601501096397232328219237938821640687454613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18324002240190314894867625538569890618453005199 : Int) * 124798601501096397232328219237938821640687454613 = (18324002240190314894867625538569890618453005199 : Int) * 124798601501096397232328219237938821640687454613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH4)) = q11EdgeS000G019082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 3 2 q11EdgeS000G019082P04LogH4 q11EdgeS000G019082P04LogH3 q11EdgeS000G019082P04LogH4_exact hBridge32
theorem q11EdgeS000G019082P04LogH2_exact : hsum (q11EdgeS000G019082P04LogY ^ 2) 2 4 = q11EdgeS000G019082P04LogH2 := by
  have hBridge1 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt2 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge6 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge8 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogH2 = N3.frac (1717473118330961580050413851962021081627952632591232873129297627196768) (8373710940194098109549075100402636157022854876511569827056681914931865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P04LogH3 = N3.frac (18324002240190314894867625538569890618453005199) (124798601501096397232328219237938821640687454613) := rfl
  have hInt19 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124798601501096397232328219237938821640687454613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1674742188038819621909815020080527231404570975302313965411336382986373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (466392982624937187121 : Int) * (18324002240190314894867625538569890618453005199 : Int) * (1674742188038819621909815020080527231404570975302313965411336382986373 : Int) = (8546186058428391628119766376298770044676331457783781543592248842079 : Int) * 13419558936516660041521 * 124798601501096397232328219237938821640687454613 := rfl
  have hBridge23 : ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH3) = N3.frac (8546186058428391628119766376298770044676331457783781543592248842079) (1674742188038819621909815020080527231404570975302313965411336382986373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1674742188038819621909815020080527231404570975302313965411336382986373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8373710940194098109549075100402636157022854876511569827056681914931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1674742188038819621909815020080527231404570975302313965411336382986373 + (8546186058428391628119766376298770044676331457783781543592248842079 : Int) * 5) * (8373710940194098109549075100402636157022854876511569827056681914931865 : Int) = (1717473118330961580050413851962021081627952632591232873129297627196768 : Int) * 5 * 1674742188038819621909815020080527231404570975302313965411336382986373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH3)) = N3.frac (1717473118330961580050413851962021081627952632591232873129297627196768) (8373710940194098109549075100402636157022854876511569827056681914931865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8373710940194098109549075100402636157022854876511569827056681914931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8373710940194098109549075100402636157022854876511569827056681914931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1717473118330961580050413851962021081627952632591232873129297627196768 : Int) * 8373710940194098109549075100402636157022854876511569827056681914931865 = (1717473118330961580050413851962021081627952632591232873129297627196768 : Int) * 8373710940194098109549075100402636157022854876511569827056681914931865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH3)) = q11EdgeS000G019082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 2 3 q11EdgeS000G019082P04LogH3 q11EdgeS000G019082P04LogH2 q11EdgeS000G019082P04LogH3_exact hBridge32
theorem q11EdgeS000G019082P04LogH1_exact : hsum (q11EdgeS000G019082P04LogY ^ 2) 1 5 = q11EdgeS000G019082P04LogH1 := by
  have hBridge1 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt2 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge6 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge8 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogH1 = N3.frac (38258186569999539754608005195984522860655714389552749288516624441225214205451886289231080483) (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P04LogH2 = N3.frac (1717473118330961580050413851962021081627952632591232873129297627196768) (8373710940194098109549075100402636157022854876511569827056681914931865) := rfl
  have hInt19 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8373710940194098109549075100402636157022854876511569827056681914931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (466392982624937187121 : Int) * (1717473118330961580050413851962021081627952632591232873129297627196768 : Int) * (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 : Int) = (801017410236528853772827738910500865024406204543650136412992653052715252356943902302424928 : Int) * 13419558936516660041521 * 8373710940194098109549075100402636157022854876511569827056681914931865 := rfl
  have hBridge23 : ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH2) = N3.frac (801017410236528853772827738910500865024406204543650136412992653052715252356943902302424928) (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 + (801017410236528853772827738910500865024406204543650136412992653052715252356943902302424928 : Int) * 3) * (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 : Int) = (38258186569999539754608005195984522860655714389552749288516624441225214205451886289231080483 : Int) * 3 * 112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH2)) = N3.frac (38258186569999539754608005195984522860655714389552749288516624441225214205451886289231080483) (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38258186569999539754608005195984522860655714389552749288516624441225214205451886289231080483 : Int) * 112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 = (38258186569999539754608005195984522860655714389552749288516624441225214205451886289231080483 : Int) * 112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH2)) = q11EdgeS000G019082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 1 4 q11EdgeS000G019082P04LogH2 q11EdgeS000G019082P04LogH1 q11EdgeS000G019082P04LogH2_exact hBridge32
theorem q11EdgeS000G019082P04LogH0_exact : hsum (q11EdgeS000G019082P04LogY ^ 2) 0 6 = q11EdgeS000G019082P04LogH0 := by
  have hBridge1 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt2 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge6 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge8 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P04LogH0 = N3.frac (1525819417147745242033916287530242837458447735495099728985381496035472581920698642912565104551799842897146603956908) (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P04LogH1 = N3.frac (38258186569999539754608005195984522860655714389552749288516624441225214205451886289231080483) (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665) := rfl
  have hInt19 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (466392982624937187121 : Int) * (38258186569999539754608005195984522860655714389552749288516624441225214205451886289231080483 : Int) * (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 : Int) = (17843349744203400584185107324936057407995909150273318779191505599334824731814709660375190913843988377013582059443 : Int) * 13419558936516660041521 * 112371507479289032702505532371222065986893924555027297456310895364517496859284827160785966665 := rfl
  have hBridge23 : ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH1) = N3.frac (17843349744203400584185107324936057407995909150273318779191505599334824731814709660375190913843988377013582059443) (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 + (17843349744203400584185107324936057407995909150273318779191505599334824731814709660375190913843988377013582059443 : Int) * 1) * (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 : Int) = (1525819417147745242033916287530242837458447735495099728985381496035472581920698642912565104551799842897146603956908 : Int) * 1 * 1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH1)) = N3.frac (1525819417147745242033916287530242837458447735495099728985381496035472581920698642912565104551799842897146603956908) (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1525819417147745242033916287530242837458447735495099728985381496035472581920698642912565104551799842897146603956908 : Int) * 1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 = (1525819417147745242033916287530242837458447735495099728985381496035472581920698642912565104551799842897146603956908 : Int) * 1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P04LogY ^ 2) * q11EdgeS000G019082P04LogH1)) = q11EdgeS000G019082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 0 5 q11EdgeS000G019082P04LogH1 q11EdgeS000G019082P04LogH0 q11EdgeS000G019082P04LogH1_exact hBridge32
theorem q11EdgeS000G019082P04LogP0_exact : (q11EdgeS000G019082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P04LogP0 := by
  have hBridge1 : q11EdgeS000G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P04LogP1_exact : (q11EdgeS000G019082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P04LogP1 := by
  have hBridge1 : q11EdgeS000G019082P04LogP1 = N3.frac (466392982624937187121) (13419558936516660041521) := rfl
  have hBridge2 : q11EdgeS000G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt4 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge8 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge10 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (466392982624937187121 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 1 * 13419558936516660041521 := rfl
  have hBridge15 : (q11EdgeS000G019082P04LogP0 * (q11EdgeS000G019082P04LogY ^ 2)) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (466392982624937187121 : Int) * 13419558936516660041521 = (466392982624937187121 : Int) * 13419558936516660041521 := rfl
  have hBridge19 : (q11EdgeS000G019082P04LogP0 * (q11EdgeS000G019082P04LogY ^ 2)) = q11EdgeS000G019082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 0 q11EdgeS000G019082P04LogP0 q11EdgeS000G019082P04LogP1 q11EdgeS000G019082P04LogP0_exact hBridge19
theorem q11EdgeS000G019082P04LogP2_exact : (q11EdgeS000G019082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P04LogP2 := by
  have hBridge1 : q11EdgeS000G019082P04LogP2 = N3.frac (217522414241784960918656857490707768268641) (180084562050644151850401470761816481443993441) := rfl
  have hBridge2 : q11EdgeS000G019082P04LogP1 = N3.frac (466392982624937187121) (13419558936516660041521) := rfl
  have hBridge3 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt4 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge8 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge10 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge9.trans hBridge8
  have hInt11 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180084562050644151850401470761816481443993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (466392982624937187121 : Int) * (466392982624937187121 : Int) * (180084562050644151850401470761816481443993441 : Int) = (217522414241784960918656857490707768268641 : Int) * 13419558936516660041521 * 13419558936516660041521 := rfl
  have hBridge15 : (q11EdgeS000G019082P04LogP1 * (q11EdgeS000G019082P04LogY ^ 2)) = N3.frac (217522414241784960918656857490707768268641) (180084562050644151850401470761816481443993441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180084562050644151850401470761816481443993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180084562050644151850401470761816481443993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217522414241784960918656857490707768268641 : Int) * 180084562050644151850401470761816481443993441 = (217522414241784960918656857490707768268641 : Int) * 180084562050644151850401470761816481443993441 := rfl
  have hBridge19 : (q11EdgeS000G019082P04LogP1 * (q11EdgeS000G019082P04LogY ^ 2)) = q11EdgeS000G019082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 1 q11EdgeS000G019082P04LogP1 q11EdgeS000G019082P04LogP2 q11EdgeS000G019082P04LogP1_exact hBridge19
theorem q11EdgeS000G019082P04LogP3_exact : (q11EdgeS000G019082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P04LogP3 := by
  have hBridge1 : q11EdgeS000G019082P04LogP3 = N3.frac (101450927566003202617635874658506565943036724174690006813372561) (2416655393995410709826572900549101344018139935501174553263111663761) := rfl
  have hBridge2 : q11EdgeS000G019082P04LogP2 = N3.frac (217522414241784960918656857490707768268641) (180084562050644151850401470761816481443993441) := rfl
  have hBridge3 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt4 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge8 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge10 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge9.trans hBridge8
  have hInt11 : (180084562050644151850401470761816481443993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2416655393995410709826572900549101344018139935501174553263111663761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217522414241784960918656857490707768268641 : Int) * (466392982624937187121 : Int) * (2416655393995410709826572900549101344018139935501174553263111663761 : Int) = (101450927566003202617635874658506565943036724174690006813372561 : Int) * 180084562050644151850401470761816481443993441 * 13419558936516660041521 := rfl
  have hBridge15 : (q11EdgeS000G019082P04LogP2 * (q11EdgeS000G019082P04LogY ^ 2)) = N3.frac (101450927566003202617635874658506565943036724174690006813372561) (2416655393995410709826572900549101344018139935501174553263111663761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2416655393995410709826572900549101344018139935501174553263111663761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2416655393995410709826572900549101344018139935501174553263111663761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101450927566003202617635874658506565943036724174690006813372561 : Int) * 2416655393995410709826572900549101344018139935501174553263111663761 = (101450927566003202617635874658506565943036724174690006813372561 : Int) * 2416655393995410709826572900549101344018139935501174553263111663761 := rfl
  have hBridge19 : (q11EdgeS000G019082P04LogP2 * (q11EdgeS000G019082P04LogY ^ 2)) = q11EdgeS000G019082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 2 q11EdgeS000G019082P04LogP2 q11EdgeS000G019082P04LogP3 q11EdgeS000G019082P04LogP2_exact hBridge19
theorem q11EdgeS000G019082P04LogP4_exact : (q11EdgeS000G019082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P04LogP4 := by
  have hBridge1 : q11EdgeS000G019082P04LogP4 = N3.frac (47316000697574692794303761884501896572858159698495828325822259281864275078743986881) (32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481) := rfl
  have hBridge2 : q11EdgeS000G019082P04LogP3 = N3.frac (101450927566003202617635874658506565943036724174690006813372561) (2416655393995410709826572900549101344018139935501174553263111663761) := rfl
  have hBridge3 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt4 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge8 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge10 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge9.trans hBridge8
  have hInt11 : (2416655393995410709826572900549101344018139935501174553263111663761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101450927566003202617635874658506565943036724174690006813372561 : Int) * (466392982624937187121 : Int) * (32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481 : Int) = (47316000697574692794303761884501896572858159698495828325822259281864275078743986881 : Int) * 2416655393995410709826572900549101344018139935501174553263111663761 * 13419558936516660041521 := rfl
  have hBridge15 : (q11EdgeS000G019082P04LogP3 * (q11EdgeS000G019082P04LogY ^ 2)) = N3.frac (47316000697574692794303761884501896572858159698495828325822259281864275078743986881) (32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47316000697574692794303761884501896572858159698495828325822259281864275078743986881 : Int) * 32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481 = (47316000697574692794303761884501896572858159698495828325822259281864275078743986881 : Int) * 32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481 := rfl
  have hBridge19 : (q11EdgeS000G019082P04LogP3 * (q11EdgeS000G019082P04LogY ^ 2)) = q11EdgeS000G019082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 3 q11EdgeS000G019082P04LogP3 q11EdgeS000G019082P04LogP4 q11EdgeS000G019082P04LogP3_exact hBridge19
theorem q11EdgeS000G019082P04LogP5_exact : (q11EdgeS000G019082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P04LogP5 := by
  have hBridge1 : q11EdgeS000G019082P04LogP5 = N3.frac (22067850691225469521826846440798679531000086693245338644730899517138135178261086412608517081105066159601) (435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601) := rfl
  have hBridge2 : q11EdgeS000G019082P04LogP4 = N3.frac (47316000697574692794303761884501896572858159698495828325822259281864275078743986881) (32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481) := rfl
  have hBridge3 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt4 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge8 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge10 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge9.trans hBridge8
  have hInt11 : (32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47316000697574692794303761884501896572858159698495828325822259281864275078743986881 : Int) * (466392982624937187121 : Int) * (435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601 : Int) = (22067850691225469521826846440798679531000086693245338644730899517138135178261086412608517081105066159601 : Int) * 32430449488972303810246906889241577485395072021652899698791023193222942816532417651020481 * 13419558936516660041521 := rfl
  have hBridge15 : (q11EdgeS000G019082P04LogP4 * (q11EdgeS000G019082P04LogY ^ 2)) = N3.frac (22067850691225469521826846440798679531000086693245338644730899517138135178261086412608517081105066159601) (435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22067850691225469521826846440798679531000086693245338644730899517138135178261086412608517081105066159601 : Int) * 435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601 = (22067850691225469521826846440798679531000086693245338644730899517138135178261086412608517081105066159601 : Int) * 435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601 := rfl
  have hBridge19 : (q11EdgeS000G019082P04LogP4 * (q11EdgeS000G019082P04LogY ^ 2)) = q11EdgeS000G019082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 4 q11EdgeS000G019082P04LogP4 q11EdgeS000G019082P04LogP5 q11EdgeS000G019082P04LogP4_exact hBridge19
theorem q11EdgeS000G019082P04LogP6_exact : (q11EdgeS000G019082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P04LogP6 := by
  have hBridge1 : q11EdgeS000G019082P04LogP6 = N3.frac (10292290704002428501415597438543168936060229113875526446199767136723621663940692996838109930883607114316479784225654987698721) (5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121) := rfl
  have hBridge2 : q11EdgeS000G019082P04LogP5 = N3.frac (22067850691225469521826846440798679531000086693245338644730899517138135178261086412608517081105066159601) (435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601) := rfl
  have hBridge3 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hInt4 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge8 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge10 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge9.trans hBridge8
  have hInt11 : (435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22067850691225469521826846440798679531000086693245338644730899517138135178261086412608517081105066159601 : Int) * (466392982624937187121 : Int) * (5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121 : Int) = (10292290704002428501415597438543168936060229113875526446199767136723621663940692996838109930883607114316479784225654987698721 : Int) * 435202328254990430432822851430102966825527222610339512325018756258625615350327253463835472911386971001481391601 * 13419558936516660041521 := rfl
  have hBridge15 : (q11EdgeS000G019082P04LogP5 * (q11EdgeS000G019082P04LogY ^ 2)) = N3.frac (10292290704002428501415597438543168936060229113875526446199767136723621663940692996838109930883607114316479784225654987698721) (5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10292290704002428501415597438543168936060229113875526446199767136723621663940692996838109930883607114316479784225654987698721 : Int) * 5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121 = (10292290704002428501415597438543168936060229113875526446199767136723621663940692996838109930883607114316479784225654987698721 : Int) * 5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121 := rfl
  have hBridge19 : (q11EdgeS000G019082P04LogP5 * (q11EdgeS000G019082P04LogY ^ 2)) = q11EdgeS000G019082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04LogY ^ 2) 5 q11EdgeS000G019082P04LogP5 q11EdgeS000G019082P04LogP6 q11EdgeS000G019082P04LogP5_exact hBridge19
def q11EdgeS000G019082P04LogPositive : QI := ⟨((138680052703 : Rat) / 137438953472), ((277360105781 : Rat) / 274877906944)⟩
theorem q11EdgeS000G019082P04LogPositive_exact : logPos q11EdgeS000G019082P04LogArgument q11EdgeS000G019082P04LogK = q11EdgeS000G019082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P04LogArgument q11EdgeS000G019082P04LogK q11EdgeS000G019082P04LogDown q11EdgeS000G019082P04LogUp q11EdgeS000G019082P04LogY q11EdgeS000G019082P04LogH0 q11EdgeS000G019082P04LogP6 q11EdgeS000G019082P04LogPositive
    q11EdgeS000G019082P04LogDown_exact q11EdgeS000G019082P04LogUp_exact q11EdgeS000G019082P04LogY_exact q11EdgeS000G019082P04LogH0_exact q11EdgeS000G019082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P04LogDown = N3.frac (47123343225) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G019082P04LogUp = N3.frac (753973491601) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082P04LogY = N3.frac (-21596133511) (115842819961) := rfl
  have hBridge7 : q11EdgeS000G019082P04LogH0 = N3.frac (1525819417147745242033916287530242837458447735495099728985381496035472581920698642912565104551799842897146603956908) (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465) := rfl
  have hBridge8 : q11EdgeS000G019082P04LogP6 = N3.frac (10292290704002428501415597438543168936060229113875526446199767136723621663940692996838109930883607114316479784225654987698721) (5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (47123343225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47123343224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115842819961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115842819960 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21596133511 : Int) * 1 < (0 : Int) * 115842819961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21596133510 rfl
  have hBridge16 : q11EdgeS000G019082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082P04LogY) = N3.frac (21596133511) (115842819961) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21596133511) (115842819961))
  have hInt18 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21596133511 : Int) * (1525819417147745242033916287530242837458447735495099728985381496035472581920698642912565104551799842897146603956908 : Int) * (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 : Int) = (-32951799846398909059579465335700588768004109210567787433428215355650983071139292706736269897380343222555603099993626058743988 : Int) * 115842819961 * 1507976067403541841449731180205306780050451826344826410206189990436137757188883933252189913637955854520133021897465 := rfl
  have hBridge22 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0) = N3.frac (-32951799846398909059579465335700588768004109210567787433428215355650983071139292706736269897380343222555603099993626058743988) (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32951799846398909059579465335700588768004109210567787433428215355650983071139292706736269897380343222555603099993626058743988 : Int) * (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 : Int) = (-65903599692797818119158930671401177536008218421135574866856430711301966142278585413472539794760686445111206199987252117487976 : Int) * 1 * 174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) = N3.frac (-65903599692797818119158930671401177536008218421135574866856430711301966142278585413472539794760686445111206199987252117487976) (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (676547935500931333172109393629221145468902382845229211775004894413958412946514912347854185228543287608709790365298157991113124328085712975280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21596133511 : Int) * (10292290704002428501415597438543168936060229113875526446199767136723621663940692996838109930883607114316479784225654987698721 : Int) * (676547935500931333172109393629221145468902382845229211775004894413958412946514912347854185228543287608709790365298157991113124328085712975280281 : Int) = (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431 : Int) * 115842819961 * 5840223293327113770295533470876718564284730006161225029011661409359796385408668153786244527077352089363212341088238695273081520665121 := rfl
  have hBridge32 : ((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) = N3.frac (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431) (676547935500931333172109393629221145468902382845229211775004894413958412946514912347854185228543287608709790365298157991113124328085712975280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115842819961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21596133511 : Int) * (-21596133511 : Int) * (13419558936516660041521 : Int) = (466392982624937187121 : Int) * 115842819961 * 115842819961 := rfl
  have hBridge37 : (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) = N3.frac (466392982624937187121) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082P04LogY ^ 2) = (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogY) := pow_two q11EdgeS000G019082P04LogY
  have hBridge39 : (q11EdgeS000G019082P04LogY ^ 2) = N3.frac (466392982624937187121) (13419558936516660041521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13419558936516660041521 - (466392982624937187121 : Int) * 1) * (13419558936516660041521 : Int) = (12953165953891722854400 : Int) * 1 * 13419558936516660041521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2)) = N3.frac (12953165953891722854400) (13419558936516660041521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (676547935500931333172109393629221145468902382845229211775004894413958412946514912347854185228543287608709790365298157991113124328085712975280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13419558936516660041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (653034702985636193793006772668525948691075072768484377779853751061728365044428969070603603384492300433207425017014033318253815833404729878118400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12953165953891722854400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431 : Int) * 13419558936516660041521 * (653034702985636193793006772668525948691075072768484377779853751061728365044428969070603603384492300433207425017014033318253815833404729878118400 : Int) = (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431 : Int) * 676547935500931333172109393629221145468902382845229211775004894413958412946514912347854185228543287608709790365298157991113124328085712975280281 * (12953165953891722854400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))) = N3.frac (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431) (653034702985636193793006772668525948691075072768484377779853751061728365044428969070603603384492300433207425017014033318253815833404729878118400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (653034702985636193793006772668525948691075072768484377779853751061728365044428969070603603384492300433207425017014033318253815833404729878118400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431 : Int) * (326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200 : Int) = (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431 : Int) * 1 * 653034702985636193793006772668525948691075072768484377779853751061728365044428969070603603384492300433207425017014033318253815833404729878118400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2)))) = N3.frac (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431) (326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G019082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G019082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G019082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753973491601 : Int) * 68719476736 - (47123343225 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G019082P04LogUp - q11EdgeS000G019082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753973491600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47123343225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (753973491600 : Int) = (1 : Int) * 1099511627776 * (47123343225 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082P04LogUp - q11EdgeS000G019082P04LogDown) / q11EdgeS000G019082P04LogDown) = N3.frac (1) (753973491600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-65903599692797818119158930671401177536008218421135574866856430711301966142278585413472539794760686445111206199987252117487976 : Int) * 326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200 - (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431 : Int) * 174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865) * (3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200 : Int) = (-1355016294158752911679778957458212167426502152483253882728097124583271614351156925748558645189979099496679656704077659982703419351823674191712621 : Int) * 174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 * 326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) = N3.frac (-1355016294158752911679778957458212167426502152483253882728097124583271614351156925748558645189979099496679656704077659982703419351823674191712621) (3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1355016294158752911679778957458212167426502152483253882728097124583271614351156925748558645189979099496679656704077659982703419351823674191712621 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200) * (68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 : Int) = (69124689118318412512702502199916627950385527729807009227192660910205036907022631321653173745218375507872533489196116705967678994045393539610027608592404061191 : Int) * 3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) + ((q11EdgeS000G019082P04LogK : Rat) * L2.lo)) = N3.frac (69124689118318412512702502199916627950385527729807009227192660910205036907022631321653173745218375507872533489196116705967678994045393539610027608592404061191) (68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (399076762935666562873504138852988079755656988914073786421021736759945111971595481098702202068300850264737870843730798138932887453747334925516800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-65903599692797818119158930671401177536008218421135574866856430711301966142278585413472539794760686445111206199987252117487976 : Int) * 326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200 + (222273684177660627984802894780607893680184530280505091767541529661793524561915180345578522920257361442048136927669716865764641359939431 : Int) * 174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865) * (399076762935666562873504138852988079755656988914073786421021736759945111971595481098702202068300850264737870843730798138932887453747334925516800 : Int) = (-150557365474303539974582793532505386917014276835466024061887233966373106865744376154047186398583510583446411664335405285996627589444618252560571 : Int) * 174688200081725298272791616340371400338157117415967362541313599949853818074226214950258977374541858591241677705438908597298865 * 326517351492818096896503386334262974345537536384242188889926875530864182522214484535301801692246150216603712508507016659126907916702364939059200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) = N3.frac (-150557365474303539974582793532505386917014276835466024061887233966373106865744376154047186398583510583446411664335405285996627589444618252560571) (399076762935666562873504138852988079755656988914073786421021736759945111971595481098702202068300850264737870843730798138932887453747334925516800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (399076762935666562873504138852988079755656988914073786421021736759945111971595481098702202068300850264737870843730798138932887453747334925516800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753973491600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-150557365474303539974582793532505386917014276835466024061887233966373106865744376154047186398583510583446411664335405285996627589444618252560571 : Int) * 753973491600 + (1 : Int) * 399076762935666562873504138852988079755656988914073786421021736759945111971595481098702202068300850264737870843730798138932887453747334925516800) * (3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200 : Int) = (-1355016289263968176556336477136437464609922939970330037761993284425495629343034944823824453500158080491944300371828554635702775709755012786613907 : Int) * 399076762935666562873504138852988079755656988914073786421021736759945111971595481098702202068300850264737870843730798138932887453747334925516800 * 753973491600 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) + ((q11EdgeS000G019082P04LogUp - q11EdgeS000G019082P04LogDown) / q11EdgeS000G019082P04LogDown)) = N3.frac (-1355016289263968176556336477136437464609922939970330037761993284425495629343034944823824453500158080491944300371828554635702775709755012786613907) (3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1355016289263968176556336477136437464609922939970330037761993284425495629343034944823824453500158080491944300371828554635702775709755012786613907 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200) * (68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 : Int) = (69124689211679022237331443965789901817960263123565356364676365781539671938984079460584699999973581380685033412320020374404986834721812144872774533453691216889 : Int) * 3591690866420999065861537249676892717800912900226664077789195630839506007744359329888319818614707652382640837593577183250395987083726014329651200 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) + ((q11EdgeS000G019082P04LogUp - q11EdgeS000G019082P04LogDown) / q11EdgeS000G019082P04LogDown)) + ((q11EdgeS000G019082P04LogK : Rat) * L2.hi)) = N3.frac (69124689211679022237331443965789901817960263123565356364676365781539671938984079460584699999973581380685033412320020374404986834721812144872774533453691216889) (68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109440421624 : Int) * 68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 ≤ (69124689118318412512702502199916627950385527729807009227192660910205036907022631321653173745218375507872533489196116705967678994045393539610027608592404061191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65369904608099134081838728594276401042863323559915769647177978339876145564888891107048871730427938911142511546193734799438824366130656399734793429229519241216 rfl
  have hInt115 : (69124689118318412512702502199916627950385527729807009227192660910205036907022631321653173745218375507872533489196116705967678994045393539610027608592404061191 : Int) * 1099511627776 < ((1109440421624 : Int)+1) * 68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3136162027433227251274698561731226783844762458201449854111306000782156889951946941663283013047167373621603550729658130599551242003155824265206570770480758783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) + ((q11EdgeS000G019082P04LogK : Rat) * L2.lo))) = N3.frac (1109440421624) 1099511627776 := root129_rdn_cert (1109440421624 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109440423124 : Int)-1) * 68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 < (69124689211679022237331443965789901817960263123565356364676365781539671938984079460584699999973581380685033412320020374404986834721812144872774533453691216889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25851986431712374340446658010182666931162953924182144970865957291886395073280885857506180887310231763572166676949870781250473343960604151106996997298652708863 rfl
  have hInt119 : (69124689211679022237331443965789901817960263123565356364676365781539671938984079460584699999973581380685033412320020374404986834721812144872774533453691216889 : Int) * 1099511627776 ≤ (1109440423124 : Int) * 68506066635532361333113427156007627826708086018117219501289284340658302454840838048712154743475106284764115096923392930038375608133812224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42654080203819986992666769145824960895545132093935074530423327048771907381559952191205973856164874521191948419973522148787902264173208072893003002701347291136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) + ((q11EdgeS000G019082P04LogUp - q11EdgeS000G019082P04LogDown) / q11EdgeS000G019082P04LogDown)) + ((q11EdgeS000G019082P04LogK : Rat) * L2.hi))) = N3.frac (1109440423124) 1099511627776 := root129_rup_cert (1109440423124 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082P04LogPositive.lo = N3.frac (138680052703) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G019082P04LogPositive.hi = N3.frac (277360105781) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109440421624 : Int) * 137438953472 = (138680052703 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) + ((q11EdgeS000G019082P04LogK : Rat) * L2.lo))) = q11EdgeS000G019082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109440423124 : Int) * 274877906944 = (277360105781 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082P04LogY * q11EdgeS000G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P04LogY) * q11EdgeS000G019082P04LogP6) / ((1 : Rat) - (q11EdgeS000G019082P04LogY ^ 2))))) + ((q11EdgeS000G019082P04LogUp - q11EdgeS000G019082P04LogDown) / q11EdgeS000G019082P04LogDown)) + ((q11EdgeS000G019082P04LogK : Rat) * L2.hi))) = q11EdgeS000G019082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082P04LogValue : QI := ⟨((138680052703 : Rat) / 137438953472), ((277360105781 : Rat) / 274877906944)⟩
theorem q11EdgeS000G019082P04LogValue_exact : logI q11EdgeS000G019082P04LogArgument = q11EdgeS000G019082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P04LogArgument q11EdgeS000G019082P04LogK q11EdgeS000G019082P04LogPositive q11EdgeS000G019082P04LogValue q11EdgeS000G019082P04LogK_exact q11EdgeS000G019082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P04LogArgument = N3.frac (267985063208368126227740562181224764014601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (267985063208368126227740562181224764014601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267985063208368126227740562181224764014600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P04LogPositive.lo = N3.frac (138680052703) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G019082P04LogPositive.hi = N3.frac (277360105781) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G019082P04LogValue.lo = N3.frac (138680052703) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G019082P04LogValue.hi = N3.frac (277360105781) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138680052703 : Int) * 137438953472 = (138680052703 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G019082P04LogPositive.lo = q11EdgeS000G019082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277360105781 : Int) * 274877906944 = (277360105781 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G019082P04LogPositive.hi = q11EdgeS000G019082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P04AtanMagnitude : Rat := ((517562063458728706051 : Rat) / 10703909412500000000)
def q11EdgeS000G019082P04AtanReduced : Rat := ((10703909412500000000 : Rat) / 517562063458728706051)
def q11EdgeS000G019082P04AtanRatio : Rat := ((10703909412500000000 : Rat) / 517562063458728706051)
def q11EdgeS000G019082P04AtanDown : Rat := ((22739442653 : Rat) / 1099511627776)
def q11EdgeS000G019082P04AtanUp : Rat := ((11369721327 : Rat) / 549755813888)
def q11EdgeS000G019082P04AtanIndex : Nat := 0
theorem q11EdgeS000G019082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P04AtanArgument = q11EdgeS000G019082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P04AtanArgument = N3.frac (517562063458728706051) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (517562063458728706051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517562063458728706051 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P04AtanMagnitude = N3.frac (517562063458728706051) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517562063458728706051 : Int) * 10703909412500000000 = (517562063458728706051 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082P04AtanArgument = q11EdgeS000G019082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P04AtanMagnitude = q11EdgeS000G019082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P04AtanMagnitude = N3.frac (517562063458728706051) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (517562063458728706051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506858154046228706050 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (517562063458728706051 : Int) = (10703909412500000000 : Int) * 1 * (517562063458728706051 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P04AtanMagnitude) = N3.frac (10703909412500000000) (517562063458728706051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P04AtanReduced = N3.frac (10703909412500000000) (517562063458728706051) := rfl
  have hInt14 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 517562063458728706051 = (10703909412500000000 : Int) * 517562063458728706051 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P04AtanMagnitude) = q11EdgeS000G019082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P04AtanIndex_exact : atIdx q11EdgeS000G019082P04AtanReduced = q11EdgeS000G019082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P04AtanReduced = N3.frac (10703909412500000000) (517562063458728706051) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (517562063458728706051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517562063458728706050 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 517562063458728706051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431930788158728706050 rfl
  have hBridge13 : q11EdgeS000G019082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P04AtanIndex]
theorem q11EdgeS000G019082P04AtanRatio_exact : (q11EdgeS000G019082P04AtanReduced - (q11EdgeS000G019082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P04AtanReduced * ((q11EdgeS000G019082P04AtanIndex : Rat) / 4)) = q11EdgeS000G019082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P04AtanReduced = N3.frac (10703909412500000000) (517562063458728706051) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 517562063458728706051) * (517562063458728706051 : Int) = (10703909412500000000 : Int) * 517562063458728706051 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P04AtanReduced - ((q11EdgeS000G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (517562063458728706051) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 517562063458728706051 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P04AtanReduced * ((q11EdgeS000G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P04AtanReduced * ((q11EdgeS000G019082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (517562063458728706051 : Int) = (10703909412500000000 : Int) * 517562063458728706051 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P04AtanReduced - ((q11EdgeS000G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P04AtanReduced * ((q11EdgeS000G019082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (517562063458728706051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P04AtanRatio = N3.frac (10703909412500000000) (517562063458728706051) := rfl
  have hInt35 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (517562063458728706051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 517562063458728706051 = (10703909412500000000 : Int) * 517562063458728706051 := rfl
  have hBridge38 : ((q11EdgeS000G019082P04AtanReduced - ((q11EdgeS000G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P04AtanReduced * ((q11EdgeS000G019082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P04AtanDown_exact : rdn q11EdgeS000G019082P04AtanRatio = q11EdgeS000G019082P04AtanDown := by
  have hBridge1 : q11EdgeS000G019082P04AtanRatio = N3.frac (10703909412500000000) (517562063458728706051) := rfl
  have hInt2 : 0 < (517562063458728706051 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22739442653 : Int) * 517562063458728706051 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316614598068391406697 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((22739442653 : Int)+1) * 517562063458728706051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200947465390337299353 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P04AtanRatio) = N3.frac (22739442653) 1099511627776 := root129_rdn_cert (22739442653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22739442653 : Int) * 1099511627776 = (22739442653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P04AtanRatio) = q11EdgeS000G019082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P04AtanUp_exact : rup q11EdgeS000G019082P04AtanRatio = q11EdgeS000G019082P04AtanUp := by
  have hBridge1 : q11EdgeS000G019082P04AtanRatio = N3.frac (10703909412500000000) (517562063458728706051) := rfl
  have hInt2 : 0 < (517562063458728706051 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22739442654 : Int)-1) * 517562063458728706051 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316614598068391406696 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (22739442654 : Int) * 517562063458728706051 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200947465390337299354 rfl
  have hBridge5 : (rup q11EdgeS000G019082P04AtanRatio) = N3.frac (22739442654) 1099511627776 := root129_rup_cert (22739442654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P04AtanUp = N3.frac (11369721327) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22739442654 : Int) * 549755813888 = (11369721327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P04AtanRatio) = q11EdgeS000G019082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P04AtanH0 : Rat := ((8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G019082P04AtanH1 : Rat := ((2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G019082P04AtanH2 : Rat := ((1224051060597199874501780351543503435879687512892782456596025296946386391613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G019082P04AtanH3 : Rat := ((144640545155740486701734394314457213658379368488559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G019082P04AtanH4 : Rat := ((13293530275491399240662255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G019082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P04AtanP1 : Rat := ((517082252169075678409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082P04AtanP2 : Rat := ((267374055508243569128893579165463588771281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082P04AtanP3 : Rat := ((138254378793782039113707874925697364166820796739304129810971929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082P04AtanP4 : Rat := ((71488885558925313269641713410743457778351803572321989612985440218469587827330380961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082P04AtanP5 : Rat := ((36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082P04AtanP6 : Rat := ((19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082P04AtanH6_exact : hsum (-q11EdgeS000G019082P04AtanDown ^ 2) 6 0 = q11EdgeS000G019082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge8 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (-517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P04AtanH5_exact : hsum (-q11EdgeS000G019082P04AtanDown ^ 2) 5 1 = q11EdgeS000G019082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge8 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (-517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-517082252169075678409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH6)) = q11EdgeS000G019082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P04AtanDown ^ 2) 5 0 q11EdgeS000G019082P04AtanH6 q11EdgeS000G019082P04AtanH5 q11EdgeS000G019082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fe0d454b1cbce12d : q11EdgeS000G019082P04AtanH4 = N3.frac (13293530275491399240662255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanH4_exact : hsum (-q11EdgeS000G019082P04AtanDown ^ 2) 4 2 = q11EdgeS000G019082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge8 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (-517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P04AtanH4 = N3.frac (13293530275491399240662255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe0d454b1cbce12d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-517082252169075678409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-517082252169075678409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH5) = N3.frac (-517082252169075678409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-517082252169075678409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293530275491399240662255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH5)) = N3.frac (13293530275491399240662255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293530275491399240662255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293530275491399240662255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH5)) = q11EdgeS000G019082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P04AtanDown ^ 2) 4 1 q11EdgeS000G019082P04AtanH5 q11EdgeS000G019082P04AtanH4 q11EdgeS000G019082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f0c80a9056d738bb : q11EdgeS000G019082P04AtanH3 = N3.frac (144640545155740486701734394314457213658379368488559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanH3_exact : hsum (-q11EdgeS000G019082P04AtanDown ^ 2) 3 3 = q11EdgeS000G019082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge8 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (-517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P04AtanH3 = N3.frac (144640545155740486701734394314457213658379368488559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0c80a9056d738bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P04AtanH4 = N3.frac (13293530275491399240662255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe0d454b1cbce12d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-517082252169075678409 : Int) * (13293530275491399240662255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6873848574128885775772017779257898222564752295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH4) = N3.frac (-6873848574128885775772017779257898222564752295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6873848574128885775772017779257898222564752295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144640545155740486701734394314457213658379368488559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH4)) = N3.frac (144640545155740486701734394314457213658379368488559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144640545155740486701734394314457213658379368488559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144640545155740486701734394314457213658379368488559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH4)) = q11EdgeS000G019082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P04AtanDown ^ 2) 3 2 q11EdgeS000G019082P04AtanH4 q11EdgeS000G019082P04AtanH3 q11EdgeS000G019082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26783b79cae52b5b : q11EdgeS000G019082P04AtanH2 = N3.frac (1224051060597199874501780351543503435879687512892782456596025296946386391613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanH2_exact : hsum (-q11EdgeS000G019082P04AtanDown ^ 2) 2 4 = q11EdgeS000G019082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge8 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (-517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P04AtanH2 = N3.frac (1224051060597199874501780351543503435879687512892782456596025296946386391613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26783b79cae52b5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P04AtanH3 = N3.frac (144640545155740486701734394314457213658379368488559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0c80a9056d738bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-517082252169075678409 : Int) * (144640545155740486701734394314457213658379368488559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-74791058844093179888963294267819117751765528404296276449560109879822631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH3) = N3.frac (-74791058844093179888963294267819117751765528404296276449560109879822631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-74791058844093179888963294267819117751765528404296276449560109879822631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224051060597199874501780351543503435879687512892782456596025296946386391613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH3)) = N3.frac (1224051060597199874501780351543503435879687512892782456596025296946386391613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224051060597199874501780351543503435879687512892782456596025296946386391613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224051060597199874501780351543503435879687512892782456596025296946386391613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH3)) = q11EdgeS000G019082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P04AtanDown ^ 2) 2 3 q11EdgeS000G019082P04AtanH3 q11EdgeS000G019082P04AtanH2 q11EdgeS000G019082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b13d800ae1cf4366 : q11EdgeS000G019082P04AtanH1 = N3.frac (2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanH1_exact : hsum (-q11EdgeS000G019082P04AtanDown ^ 2) 1 5 = q11EdgeS000G019082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge8 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (-517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P04AtanH1 = N3.frac (2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b13d800ae1cf4366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P04AtanH2 = N3.frac (1224051060597199874501780351543503435879687512892782456596025296946386391613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26783b79cae52b5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-517082252169075678409 : Int) * (1224051060597199874501780351543503435879687512892782456596025296946386391613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-632935079183545839479225499652624606409930773920859585148038142722632772571539907739013522783717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH2) = N3.frac (-632935079183545839479225499652624606409930773920859585148038142722632772571539907739013522783717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-632935079183545839479225499652624606409930773920859585148038142722632772571539907739013522783717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH2)) = N3.frac (2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH2)) = q11EdgeS000G019082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P04AtanDown ^ 2) 1 4 q11EdgeS000G019082P04AtanH2 q11EdgeS000G019082P04AtanH1 q11EdgeS000G019082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_792b5a911d08f979 : q11EdgeS000G019082P04AtanH0 = N3.frac (8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanH0_exact : hsum (-q11EdgeS000G019082P04AtanDown ^ 2) 0 6 = q11EdgeS000G019082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge8 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (-517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P04AtanH0 = N3.frac (8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_792b5a911d08f979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P04AtanH1 = N3.frac (2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b13d800ae1cf4366
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-517082252169075678409 : Int) * (2466432091409467599326770845126180067759713792548013089703685018891941150504068295368782196888961563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1275348260648091039485704787847466785909696568889354624824189064113970192110519500815470388218796681716642461507749993267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH1) = N3.frac (-1275348260648091039485704787847466785909696568889354624824189064113970192110519500815470388218796681716642461507749993267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1275348260648091039485704787847466785909696568889354624824189064113970192110519500815470388218796681716642461507749993267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH1)) = N3.frac (8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P04AtanDown ^ 2)) * q11EdgeS000G019082P04AtanH1)) = q11EdgeS000G019082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P04AtanDown ^ 2) 0 5 q11EdgeS000G019082P04AtanH1 q11EdgeS000G019082P04AtanH0 q11EdgeS000G019082P04AtanH1_exact hBridge33
theorem q11EdgeS000G019082P04AtanP0_exact : (q11EdgeS000G019082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d74301f2a585d46 : q11EdgeS000G019082P04AtanP1 = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanP1_exact : (q11EdgeS000G019082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P04AtanP1 = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d74301f2a585d46
  have hBridge2 : q11EdgeS000G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge10 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (517082252169075678409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P04AtanP0 * (q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (517082252169075678409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (517082252169075678409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P04AtanP0 * (q11EdgeS000G019082P04AtanDown ^ 2)) = q11EdgeS000G019082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04AtanDown ^ 2) 0 q11EdgeS000G019082P04AtanP0 q11EdgeS000G019082P04AtanP1 q11EdgeS000G019082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49fa226bd017a84a : q11EdgeS000G019082P04AtanP2 = N3.frac (267374055508243569128893579165463588771281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanP2_exact : (q11EdgeS000G019082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P04AtanP2 = N3.frac (267374055508243569128893579165463588771281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49fa226bd017a84a
  have hBridge2 : q11EdgeS000G019082P04AtanP1 = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d74301f2a585d46
  have hBridge3 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge10 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (517082252169075678409 : Int) * (517082252169075678409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (267374055508243569128893579165463588771281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P04AtanP1 * (q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (267374055508243569128893579165463588771281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267374055508243569128893579165463588771281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (267374055508243569128893579165463588771281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P04AtanP1 * (q11EdgeS000G019082P04AtanDown ^ 2)) = q11EdgeS000G019082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04AtanDown ^ 2) 1 q11EdgeS000G019082P04AtanP1 q11EdgeS000G019082P04AtanP2 q11EdgeS000G019082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_abd85b03d704c72f : q11EdgeS000G019082P04AtanP3 = N3.frac (138254378793782039113707874925697364166820796739304129810971929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanP3_exact : (q11EdgeS000G019082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P04AtanP3 = N3.frac (138254378793782039113707874925697364166820796739304129810971929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_abd85b03d704c72f
  have hBridge2 : q11EdgeS000G019082P04AtanP2 = N3.frac (267374055508243569128893579165463588771281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49fa226bd017a84a
  have hBridge3 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge10 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267374055508243569128893579165463588771281 : Int) * (517082252169075678409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (138254378793782039113707874925697364166820796739304129810971929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P04AtanP2 * (q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (138254378793782039113707874925697364166820796739304129810971929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138254378793782039113707874925697364166820796739304129810971929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (138254378793782039113707874925697364166820796739304129810971929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P04AtanP2 * (q11EdgeS000G019082P04AtanDown ^ 2)) = q11EdgeS000G019082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04AtanDown ^ 2) 2 q11EdgeS000G019082P04AtanP2 q11EdgeS000G019082P04AtanP3 q11EdgeS000G019082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd1bcc486adddfa0 : q11EdgeS000G019082P04AtanP4 = N3.frac (71488885558925313269641713410743457778351803572321989612985440218469587827330380961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanP4_exact : (q11EdgeS000G019082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P04AtanP4 = N3.frac (71488885558925313269641713410743457778351803572321989612985440218469587827330380961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd1bcc486adddfa0
  have hBridge2 : q11EdgeS000G019082P04AtanP3 = N3.frac (138254378793782039113707874925697364166820796739304129810971929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_abd85b03d704c72f
  have hBridge3 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge10 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138254378793782039113707874925697364166820796739304129810971929 : Int) * (517082252169075678409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (71488885558925313269641713410743457778351803572321989612985440218469587827330380961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P04AtanP3 * (q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (71488885558925313269641713410743457778351803572321989612985440218469587827330380961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71488885558925313269641713410743457778351803572321989612985440218469587827330380961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (71488885558925313269641713410743457778351803572321989612985440218469587827330380961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P04AtanP3 * (q11EdgeS000G019082P04AtanDown ^ 2)) = q11EdgeS000G019082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04AtanDown ^ 2) 3 q11EdgeS000G019082P04AtanP3 q11EdgeS000G019082P04AtanP4 q11EdgeS000G019082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f4ec0f75bb26edf : q11EdgeS000G019082P04AtanP5 = N3.frac (36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanP5_exact : (q11EdgeS000G019082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P04AtanP5 = N3.frac (36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f4ec0f75bb26edf
  have hBridge2 : q11EdgeS000G019082P04AtanP4 = N3.frac (71488885558925313269641713410743457778351803572321989612985440218469587827330380961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd1bcc486adddfa0
  have hBridge3 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge10 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71488885558925313269641713410743457778351803572321989612985440218469587827330380961 : Int) * (517082252169075678409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P04AtanP4 * (q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P04AtanP4 * (q11EdgeS000G019082P04AtanDown ^ 2)) = q11EdgeS000G019082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04AtanDown ^ 2) 4 q11EdgeS000G019082P04AtanP4 q11EdgeS000G019082P04AtanP5 q11EdgeS000G019082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5f8dffd4b796ba1 : q11EdgeS000G019082P04AtanP6 = N3.frac (19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanP6_exact : (q11EdgeS000G019082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P04AtanP6 = N3.frac (19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b5f8dffd4b796ba1
  have hBridge2 : q11EdgeS000G019082P04AtanP5 = N3.frac (36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f4ec0f75bb26edf
  have hBridge3 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22739442653 : Int) * (22739442653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (517082252169075678409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P04AtanDown ^ 2) = (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanDown) := pow_two q11EdgeS000G019082P04AtanDown
  have hBridge10 : (q11EdgeS000G019082P04AtanDown ^ 2) = N3.frac (517082252169075678409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36965633949866411509850480889593350781583670832371178401062169960581791128045039268972296684357492371049 : Int) * (517082252169075678409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P04AtanP5 * (q11EdgeS000G019082P04AtanDown ^ 2)) = N3.frac (19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P04AtanP5 * (q11EdgeS000G019082P04AtanDown ^ 2)) = q11EdgeS000G019082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P04AtanDown ^ 2) 5 q11EdgeS000G019082P04AtanP5 q11EdgeS000G019082P04AtanP6 q11EdgeS000G019082P04AtanP5_exact hBridge19
def q11EdgeS000G019082P04AtanSeries : QI := ⟨((3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Rat) / (45045 * 2 ^ 520)), ((3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G019082P04AtanShifted : QI := ⟨((3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Rat) / (45045 * 2 ^ 520)), ((3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G019082P04AtanPositive : QI := ⟨((4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G019082P04AtanValue : QI := ⟨((852186312367 : Rat) / 549755813888), ((53261644523 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_9f7b8f4f5ea48dc9 : q11EdgeS000G019082P04AtanSeries.lo = N3.frac (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d12986d229ea146 : q11EdgeS000G019082P04AtanSeries.hi = N3.frac (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanSeries_exact : atser q11EdgeS000G019082P04AtanRatio = q11EdgeS000G019082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P04AtanRatio q11EdgeS000G019082P04AtanDown q11EdgeS000G019082P04AtanUp q11EdgeS000G019082P04AtanH0 q11EdgeS000G019082P04AtanP6 q11EdgeS000G019082P04AtanSeries
    q11EdgeS000G019082P04AtanDown_exact q11EdgeS000G019082P04AtanUp_exact q11EdgeS000G019082P04AtanH0_exact q11EdgeS000G019082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P04AtanDown = N3.frac (22739442653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P04AtanUp = N3.frac (11369721327) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082P04AtanH0 = N3.frac (8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_792b5a911d08f979
  have hBridge7 : q11EdgeS000G019082P04AtanP6 = N3.frac (19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b5f8dffd4b796ba1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22739442653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22739442653 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22739442653 : Int) * (8946220479310490172118274226202588677766520875584370117333410481349230040096244219890905678727458789243687848424062314554573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (203432067550375064250203596300061715198218897573678132146229968921549942562473436038891971597655091154427653071471921427112159972402169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanH0) = N3.frac (203432067550375064250203596300061715198218897573678132146229968921549942562473436038891971597655091154427653071471921427112159972402169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22739442653 : Int) * (19114273255654568800564632662624229228930130251960972956894688741482738058954176385935181295468241814429400883265151625981041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (434647920550728675217882458451754357039583105408286985347390615597231464281009027082819850843458333521954029302155462792345586684741773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanP6) = N3.frac (434647920550728675217882458451754357039583105408286985347390615597231464281009027082819850843458333521954029302155462792345586684741773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (434647920550728675217882458451754357039583105408286985347390615597231464281009027082819850843458333521954029302155462792345586684741773 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (434647920550728675217882458451754357039583105408286985347390615597231464281009027082819850843458333521954029302155462792345586684741773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanP6) / (13 : Rat)) = N3.frac (434647920550728675217882458451754357039583105408286985347390615597231464281009027082819850843458333521954029302155462792345586684741773) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((203432067550375064250203596300061715198218897573678132146229968921549942562473436038891971597655091154427653071471921427112159972402169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (434647920550728675217882458451754357039583105408286985347390615597231464281009027082819850843458333521954029302155462792345586684741773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanH0) - ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanP6) / (13 : Rat))) = N3.frac (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((203432067550375064250203596300061715198218897573678132146229968921549942562473436038891971597655091154427653071471921427112159972402169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (434647920550728675217882458451754357039583105408286985347390615597231464281009027082819850843458333521954029302155462792345586684741773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3197145626990065167211976048745867451484745946662762480585000658997589479771185838651689378205394842577345565662095673548635269867372840676468760374205871488117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanH0) + ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanP6) / (13 : Rat))) = N3.frac (3197145626990065167211976048745867451484745946662762480585000658997589479771185838651689378205394842577345565662095673548635269867372840676468760374205871488117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11369721327 : Int) * 1099511627776 - (22739442653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082P04AtanUp - q11EdgeS000G019082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3197145626990065167211976048745867451484745946662762480585000658997589479771185838651689378205394842577345565662095673548635269867372840676468760374205871488117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanH0) + ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P04AtanUp - q11EdgeS000G019082P04AtanDown)) = N3.frac (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P04AtanSeries.lo = N3.frac (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f7b8f4f5ea48dc9
  have hBridge52 : q11EdgeS000G019082P04AtanSeries.hi = N3.frac (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d12986d229ea146
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanH0) - ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanP6) / (13 : Rat))) = q11EdgeS000G019082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanH0) + ((q11EdgeS000G019082P04AtanDown * q11EdgeS000G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P04AtanUp - q11EdgeS000G019082P04AtanDown)) = q11EdgeS000G019082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0e8fee43f6f446ac : q11EdgeS000G019082P04AtanShifted.lo = N3.frac (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f371b11a313510c1 : q11EdgeS000G019082P04AtanShifted.hi = N3.frac (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanShifted_exact : atanS q11EdgeS000G019082P04AtanReduced = q11EdgeS000G019082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P04AtanReduced q11EdgeS000G019082P04AtanRatio q11EdgeS000G019082P04AtanIndex q11EdgeS000G019082P04AtanSeries q11EdgeS000G019082P04AtanShifted
    q11EdgeS000G019082P04AtanIndex_exact q11EdgeS000G019082P04AtanRatio_exact q11EdgeS000G019082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P04AtanSeries.lo = N3.frac (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f7b8f4f5ea48dc9
  have hBridge5 : q11EdgeS000G019082P04AtanSeries.hi = N3.frac (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d12986d229ea146
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P04AtanSeries.lo) = N3.frac (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P04AtanSeries.hi) = N3.frac (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P04AtanShifted.lo = N3.frac (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e8fee43f6f446ac
  have hBridge17 : q11EdgeS000G019082P04AtanShifted.hi = N3.frac (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f371b11a313510c1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P04AtanSeries.lo) = q11EdgeS000G019082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P04AtanSeries.hi) = q11EdgeS000G019082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_77246c018923e727 : q11EdgeS000G019082P04AtanPositive.lo = N3.frac (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54f72c8600938131 : q11EdgeS000G019082P04AtanPositive.hi = N3.frac (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P04AtanPositive_exact : atanP q11EdgeS000G019082P04AtanMagnitude = q11EdgeS000G019082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P04AtanMagnitude q11EdgeS000G019082P04AtanReduced q11EdgeS000G019082P04AtanShifted q11EdgeS000G019082P04AtanPositive
    q11EdgeS000G019082P04AtanReduced_exact q11EdgeS000G019082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P04AtanMagnitude = N3.frac (517562063458728706051) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (517562063458728706051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506858154046228706050 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P04AtanShifted.lo = N3.frac (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e8fee43f6f446ac
  have hBridge24 : q11EdgeS000G019082P04AtanShifted.hi = N3.frac (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f371b11a313510c1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3197145627130684330660959918808451498700779122905208083921344284488040205017510708626825720563714030989840561502990077660999031195698294740942301185827712466037 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P04AtanShifted.hi) = N3.frac (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3197145626990065167208963938656450901765486021225691822890716348077110050962728421685600564157927450019661624095750507297328128444308903319317805458480611001227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P04AtanShifted.lo) = N3.frac (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P04AtanPositive.lo = N3.frac (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77246c018923e727
  have hBridge46 : q11EdgeS000G019082P04AtanPositive.hi = N3.frac (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54f72c8600938131
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P04AtanShifted.hi) = q11EdgeS000G019082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P04AtanShifted.lo) = q11EdgeS000G019082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P04AtanValue_exact : atanI q11EdgeS000G019082P04AtanArgument = q11EdgeS000G019082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P04AtanArgument q11EdgeS000G019082P04AtanMagnitude q11EdgeS000G019082P04AtanPositive q11EdgeS000G019082P04AtanValue
    q11EdgeS000G019082P04AtanMagnitude_exact q11EdgeS000G019082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P04AtanArgument = N3.frac (517562063458728706051) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (517562063458728706051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517562063458728706051 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P04AtanPositive.lo = N3.frac (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77246c018923e727
  have hBridge10 : q11EdgeS000G019082P04AtanPositive.hi = N3.frac (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54f72c8600938131
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704372624734 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 991139913569522427109130215290637963019791850684546746312808597802070257843390516907622179788278304078836624297308082756122721574492840090371030781451188160112748749737951232 rfl
  have hInt13 : (4571293882283997649341056739816998081684715085985367396158524477486469685471463517994506648666188369059278408688969764434471246091906397285367014825375627979964283598528811807 : Int) * 1099511627776 < ((1704372624734 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1957857685084111783585752382581346113212180968595650322532688595715736679337580789586715846388128751098397189433210785216081104847695310511372639723817650239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P04AtanPositive.lo) = N3.frac (1704372624734) 1099511627776 := root129_rdn_cert (1704372624734 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704372624736 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 991139929844976704107393661155148440819032116556224593980648127689093928360079308188139241641293254760256698065375818811692442804724541682180903946785646265878453218101428223 rfl
  have hInt17 : (4571293882286679747047375747817437894983201650724901195419815642249888228990869193944342562098236310708521395080823623791085391058374493628356552934219721150438402646855937249 : Int) * 1099511627776 ≤ (1704372624736 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1957857668808657506587488936716835635412940702723972474864849065828713008820891998306198784535113800416977115665143049160511383617463608919562766558483192134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G019082P04AtanPositive.hi) = N3.frac (1704372624736) 1099511627776 := root129_rup_cert (1704372624736 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P04AtanValue.lo = N3.frac (852186312367) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G019082P04AtanValue.hi = N3.frac (53261644523) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704372624734 : Int) * 549755813888 = (852186312367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P04AtanPositive.lo) = q11EdgeS000G019082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704372624736 : Int) * 34359738368 = (53261644523 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P04AtanPositive.hi) = q11EdgeS000G019082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P04 : EV := ⟨⟨((-843714983321 : Rat) / 1099511627776), ((-421857491039 : Rat) / 549755813888)⟩, ⟨((138680052703 : Rat) / 274877906944), ((277360105781 : Rat) / 549755813888)⟩, ⟨((852186312367 : Rat) / 549755813888), ((53261644523 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS000G019082P04AtU_exact : edge q11EdgeS000G019082P04U q11EdgeS000G019082Y = q11EdgeS000G019082P04 := by
  refine q11Edge082_exact q11EdgeS000G019082P04U q11EdgeS000G019082Y q11EdgeS000G019082P04LogArgument q11EdgeS000G019082P04AtanArgument q11EdgeS000G019082P04LogValue q11EdgeS000G019082P04AtanValue q11EdgeS000G019082P04
    q11EdgeS000G019082P04LogArgument_exact q11EdgeS000G019082P04AtanArgument_exact q11EdgeS000G019082P04LogValue_exact q11EdgeS000G019082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P04U = N3.frac (517562063458728706051) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (517562063458728706051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517562063458728706051 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P04LogValue.lo = N3.frac (138680052703) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G019082P04LogValue.hi = N3.frac (277360105781) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (138680052703 : Int) * (274877906944 : Int) = (138680052703 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.lo) = N3.frac (138680052703) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (277360105781 : Int) * (549755813888 : Int) = (277360105781 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.hi) = N3.frac (277360105781) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P04AtanValue.lo = N3.frac (852186312367) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G019082P04AtanValue.hi = N3.frac (53261644523) (34359738368) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((138680052703 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136197854241 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.lo) - (1 : Rat)) = N3.frac (-136197854241) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (517562063458728706051 : Int) * (-136197854241 : Int) * (85918563721305207680039649280000 : Int) = (-70490842479623124625896632712291 : Int) * 312569913953867245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.lo) - (1 : Rat))) = N3.frac (-70490842479623124625896632712291) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (82614003578178084307730432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (852186312367 : Int) * (82614003578178084307730432 : Int) = (4385444754879229064609375 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P04AtanValue.lo) = N3.frac (4385444754879229064609375) (82614003578178084307730432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (82614003578178084307730432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-70490842479623124625896632712291 : Int) * 82614003578178084307730432 + (4385444754879229064609375 : Int) * 85918563721305207680039649280000) * (85918563721305207680039649280000 : Int) = (-65929979934548726398702882712291 : Int) * 85918563721305207680039649280000 * 82614003578178084307730432 := rfl
  have hBridge57 : ((q11EdgeS000G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P04AtanValue.lo)) = N3.frac (-65929979934548726398702882712291) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((277360105781 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272395708107 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.hi) - (1 : Rat)) = N3.frac (-272395708107) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (517562063458728706051 : Int) * (-272395708107 : Int) * (171837127442610415360079298560000 : Int) = (-140981684765160475454770000655457 : Int) * 312569913953867245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.hi) - (1 : Rat))) = N3.frac (-140981684765160475454770000655457) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67123877907269693500030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (53261644523 : Int) * (67123877907269693500030976 : Int) = (3563173863343554829609375 : Int) * 62513982790773449 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P04AtanValue.hi) = N3.frac (3563173863343554829609375) (67123877907269693500030976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67123877907269693500030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-140981684765160475454770000655457 : Int) * 67123877907269693500030976 + (3563173863343554829609375 : Int) * 171837127442610415360079298560000) * (171837127442610415360079298560000 : Int) = (-131859959675000975090970000655457 : Int) * 171837127442610415360079298560000 * 67123877907269693500030976 := rfl
  have hBridge77 : ((q11EdgeS000G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P04AtanValue.hi)) = N3.frac (-131859959675000975090970000655457) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85918563721305207680039649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-843714983321 : Int) * 85918563721305207680039649280000 ≤ (-65929979934548726398702882712291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10610887489624850919202366685184 rfl
  have hInt80 : (-65929979934548726398702882712291 : Int) * 1099511627776 < ((-843714983321 : Int)+1) * 85918563721305207680039649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75307676231680356760837282594815 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P04AtanValue.lo))) = N3.frac (-843714983321) 1099511627776 := root129_rdn_cert (-843714983321 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171837127442610415360079298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-843714982078 : Int)-1) * 171837127442610415360079298560000 < (-131859959675000975090970000655457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10843639848396617103977499066367 rfl
  have hInt84 : (-131859959675000975090970000655457 : Int) * 1099511627776 ≤ (-843714982078 : Int) * 171837127442610415360079298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160993487594213798256101799493632 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P04AtanValue.hi))) = N3.frac (-843714982078) 1099511627776 := root129_rup_cert (-843714982078 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P04.g.lo = N3.frac (-843714983321) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-843714983321 : Int) * 1099511627776 = (-843714983321 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P04AtanValue.lo))) = q11EdgeS000G019082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P04.g.hi = N3.frac (-421857491039) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-843714982078 : Int) * 549755813888 = (-421857491039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P04AtanValue.hi))) = q11EdgeS000G019082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P04.l.lo = N3.frac (138680052703) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (138680052703 : Int) * 274877906944 = (138680052703 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.lo) = q11EdgeS000G019082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P04.l.hi = N3.frac (277360105781) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (277360105781 : Int) * 549755813888 = (277360105781 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P04LogValue.hi) = q11EdgeS000G019082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P04.a.lo = N3.frac (852186312367) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852186312367 : Int) * 549755813888 = (852186312367 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G019082P04AtanValue.lo = q11EdgeS000G019082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P04.a.hi = N3.frac (53261644523) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53261644523 : Int) * 34359738368 = (53261644523 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS000G019082P04AtanValue.hi = q11EdgeS000G019082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P04_exact : edge (q11EdgeS000G019082X - pinnedEdge 4) q11EdgeS000G019082Y = q11EdgeS000G019082P04 := by
  rw [q11EdgeS000G019082P04U_exact]
  exact q11EdgeS000G019082P04AtU_exact

end Li2Lean.P0.Q11Data
end
