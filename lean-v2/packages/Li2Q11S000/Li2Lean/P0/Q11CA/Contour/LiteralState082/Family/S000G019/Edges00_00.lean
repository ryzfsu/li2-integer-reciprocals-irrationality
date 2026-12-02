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
def q11EdgeS000G019082P00U : Rat := ((673847020435662328551 : Rat) / 312569913953867245000)
def q11EdgeS000G019082P00LogArgument : Rat := ((454184380626730929925662450558479469759601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082P00AtanArgument : Rat := ((673847020435662328551 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082P00U_exact : q11EdgeS000G019082X - pinnedEdge 0 = q11EdgeS000G019082P00U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (8 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (673847020435662328551 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 0) = N3.frac (673847020435662328551) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P00U = N3.frac (673847020435662328551) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673847020435662328551 : Int) * 312569913953867245000 = (673847020435662328551 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 0) = q11EdgeS000G019082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P00LogArgument_exact : q11EdgeS000G019082P00U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P00LogArgument := by
  have hBridge1 : q11EdgeS000G019082P00U = N3.frac (673847020435662328551) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673847020435662328551 : Int) * (673847020435662328551 : Int) * (97699951109127973476262091083890025000000 : Int) = (454069806950019923830506200558479469759601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082P00U * q11EdgeS000G019082P00U) = N3.frac (454069806950019923830506200558479469759601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00U ^ 2) = (q11EdgeS000G019082P00U * q11EdgeS000G019082P00U) := pow_two q11EdgeS000G019082P00U
  have hBridge8 : (q11EdgeS000G019082P00U ^ 2) = N3.frac (454069806950019923830506200558479469759601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((454069806950019923830506200558479469759601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (454184380626730929925662450558479469759601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P00U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (454184380626730929925662450558479469759601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P00LogArgument = N3.frac (454184380626730929925662450558479469759601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454184380626730929925662450558479469759601 : Int) * 97699951109127973476262091083890025000000 = (454184380626730929925662450558479469759601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082P00U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P00AtanArgument_exact : q11EdgeS000G019082P00U / q11EdgeS000G019082Y = q11EdgeS000G019082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P00U = N3.frac (673847020435662328551) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673847020435662328551 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (673847020435662328551 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P00U / q11EdgeS000G019082Y) = N3.frac (673847020435662328551) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P00AtanArgument = N3.frac (673847020435662328551) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673847020435662328551 : Int) * 10703909412500000000 = (673847020435662328551 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082P00U / q11EdgeS000G019082Y) = q11EdgeS000G019082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P00LogK : Int := 2
def q11EdgeS000G019082P00LogDown : Rat := ((1277843545427 : Rat) / 1099511627776)
def q11EdgeS000G019082P00LogUp : Rat := ((319460886357 : Rat) / 274877906944)
def q11EdgeS000G019082P00LogY : Rat := ((178331917651 : Rat) / 2377355173203)
theorem q11EdgeS000G019082P00LogK_exact : logRed q11EdgeS000G019082P00LogArgument = q11EdgeS000G019082P00LogK := by
  have hBridge1 : q11EdgeS000G019082P00LogArgument = N3.frac (454184380626730929925662450558479469759601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10171431867324715350368945865700961400401 : Int) * 454184380626730929925662450558479469759601 + (-47284624304343753724587800530036083722311 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P00LogArgument.num = (454184380626730929925662450558479469759601 : Int) ∧ q11EdgeS000G019082P00LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (10171431867324715350368945865700961400401) (-47284624304343753724587800530036083722311) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454184380626730929925662450558479469759601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454184380626730929925662450558479469759601 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454184380626730929925662450558479469759601 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (454184380626730929925662450558479469759601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (454184380626730929925662450558479469759601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P00LogArgument / pow2z (2 : Int)) = N3.frac (454184380626730929925662450558479469759601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (390799804436511893905048364335560100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390799804436511893905048364335560099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454184380626730929925662450558479469759601 : Int) * 3 ≤ (4 : Int) * 390799804436511893905048364335560100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200646075865854785843206105666801990721197 rfl
  have hBridge42 : (q11EdgeS000G019082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (390799804436511893905048364335560100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390799804436511893905048364335560099999999 rfl
  have hInt45 : (2 : Int) * 390799804436511893905048364335560100000000 ≤ (454184380626730929925662450558479469759601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580953533007169001966890623004318209278803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454184380626730929925662450558479469759601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G019082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G019082P00LogDown_exact : rdn (q11EdgeS000G019082P00LogArgument / pow2z q11EdgeS000G019082P00LogK) = q11EdgeS000G019082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogArgument = N3.frac (454184380626730929925662450558479469759601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390799804436511893905048364335560100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454184380626730929925662450558479469759601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (454184380626730929925662450558479469759601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P00LogArgument / pow2z q11EdgeS000G019082P00LogK) = N3.frac (454184380626730929925662450558479469759601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390799804436511893905048364335560100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277843545427 : Int) * 390799804436511893905048364335560100000000 ≤ (454184380626730929925662450558479469759601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681383449837712215542759017600214277376 rfl
  have hInt18 : (454184380626730929925662450558479469759601 : Int) * 1099511627776 < ((1277843545427 : Int)+1) * 390799804436511893905048364335560100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390118420986674181689505605317959885722623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P00LogArgument / pow2z q11EdgeS000G019082P00LogK)) = N3.frac (1277843545427) 1099511627776 := root129_rdn_cert (1277843545427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P00LogDown = N3.frac (1277843545427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277843545427 : Int) * 1099511627776 = (1277843545427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P00LogArgument / pow2z q11EdgeS000G019082P00LogK)) = q11EdgeS000G019082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P00LogUp_exact : rup (q11EdgeS000G019082P00LogArgument / pow2z q11EdgeS000G019082P00LogK) = q11EdgeS000G019082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogArgument = N3.frac (454184380626730929925662450558479469759601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390799804436511893905048364335560100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454184380626730929925662450558479469759601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (454184380626730929925662450558479469759601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P00LogArgument / pow2z q11EdgeS000G019082P00LogK) = N3.frac (454184380626730929925662450558479469759601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390799804436511893905048364335560100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277843545428 : Int)-1) * 390799804436511893905048364335560100000000 < (454184380626730929925662450558479469759601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681383449837712215542759017600214277375 rfl
  have hInt18 : (454184380626730929925662450558479469759601 : Int) * 1099511627776 ≤ (1277843545428 : Int) * 390799804436511893905048364335560100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390118420986674181689505605317959885722624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P00LogArgument / pow2z q11EdgeS000G019082P00LogK)) = N3.frac (1277843545428) 1099511627776 := root129_rup_cert (1277843545428 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P00LogUp = N3.frac (319460886357) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277843545428 : Int) * 274877906944 = (319460886357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P00LogArgument / pow2z q11EdgeS000G019082P00LogK)) = q11EdgeS000G019082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P00LogY_exact : logCoordinate q11EdgeS000G019082P00LogDown = q11EdgeS000G019082P00LogY := by
  have hBridge1 : q11EdgeS000G019082P00LogDown = N3.frac (1277843545427) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277843545427 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178331917651 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P00LogDown - (1 : Rat)) = N3.frac (178331917651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277843545427 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377355173203 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P00LogDown + (1 : Rat)) = N3.frac (2377355173203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178331917651 : Int) * 1099511627776 * (2377355173203 : Int) = (178331917651 : Int) * 1099511627776 * (2377355173203 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P00LogDown - (1 : Rat)) / (q11EdgeS000G019082P00LogDown + (1 : Rat))) = N3.frac (178331917651) (2377355173203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P00LogDown = ((q11EdgeS000G019082P00LogDown - (1 : Rat)) / (q11EdgeS000G019082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P00LogDown = N3.frac (178331917651) (2377355173203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt23 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178331917651 : Int) * 2377355173203 = (178331917651 : Int) * 2377355173203 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P00LogDown = q11EdgeS000G019082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P00LogH0 : Rat := ((741475390912882397328812343693895470116712793302041041919066464983233093500286771078490927290270506025920586973537027815345956 : Rat) / 740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955)
def q11EdgeS000G019082P00LogH1 : Rat := ((43796605096673729862225800043947658861062569483558458171038145580937751166822967159003110027364830201 : Rat) / 130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995)
def q11EdgeS000G019082P00LogH2 : Rat := ((4652469755281096499789246614426054517089519250946990997052155089370828200736 : Rat) / 23168818735261185583469185146336242346517045371908056816494134858764429545555)
def q11EdgeS000G019082P00LogH3 : Rat := ((117639442408883957558678365263086066445619667773325 : Rat) / 819871421720969418304319939226686802673348244752479)
def q11EdgeS000G019082P00LogH4 : Rat := ((2313193121140128697418204 : Rat) / 20723331271701909140690433)
def q11EdgeS000G019082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P00LogP1 : Rat := ((31802272853083045357801 : Rat) / 5651817619555066129279209)
def q11EdgeS000G019082P00LogP2 : Rat := ((1011384558621942821864931724683958296111555601 : Rat) / 31943042404713094219648828801039745558701879665681)
def q11EdgeS000G019082P00LogP3 : Rat := ((32164327692689990086458498721746653786183475489627946094895750593401 : Rat) / 180536249885152095455604040101321368933899054846036806362291959938424126329)
def q11EdgeS000G019082P00LogP4 : Rat := ((1022898725418902096373086289808639897399217161044333791236120357409394621550876444114471201 : Rat) / 1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761)
def q11EdgeS000G019082P00LogP5 : Rat := ((32530504366842798183197191452409691109235635304232627576975265893998326433267809874804316619839235294488955189001 : Rat) / 5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049)
def q11EdgeS000G019082P00LogP6 : Rat := ((1034543975922744181354641215608656004507663563877812049897559212440028042981639389217400568547038799318759400305629049376966243624746801 : Rat) / 32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241)
theorem q11EdgeS000G019082P00LogH6_exact : hsum (q11EdgeS000G019082P00LogY ^ 2) 6 0 = q11EdgeS000G019082P00LogH6 := by
  have hBridge1 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt2 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge6 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge8 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P00LogH5_exact : hsum (q11EdgeS000G019082P00LogY ^ 2) 5 1 = q11EdgeS000G019082P00LogH5 := by
  have hBridge1 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt2 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge6 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge8 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31802272853083045357801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5651817619555066129279209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH6)) = q11EdgeS000G019082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 5 0 q11EdgeS000G019082P00LogH6 q11EdgeS000G019082P00LogH5 q11EdgeS000G019082P00LogH6_exact hBridge32
theorem q11EdgeS000G019082P00LogH4_exact : hsum (q11EdgeS000G019082P00LogY ^ 2) 4 2 = q11EdgeS000G019082P00LogH4 := by
  have hBridge1 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt2 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge6 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge8 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogH4 = N3.frac (2313193121140128697418204) (20723331271701909140690433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62169993815105727422071299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31802272853083045357801 : Int) * (1 : Int) * (62169993815105727422071299 : Int) = (31802272853083045357801 : Int) * 5651817619555066129279209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH5) = N3.frac (31802272853083045357801) (62169993815105727422071299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62169993815105727422071299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20723331271701909140690433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62169993815105727422071299 + (31802272853083045357801 : Int) * 9) * (20723331271701909140690433 : Int) = (2313193121140128697418204 : Int) * 9 * 62169993815105727422071299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH5)) = N3.frac (2313193121140128697418204) (20723331271701909140690433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20723331271701909140690433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20723331271701909140690433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2313193121140128697418204 : Int) * 20723331271701909140690433 = (2313193121140128697418204 : Int) * 20723331271701909140690433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH5)) = q11EdgeS000G019082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 4 1 q11EdgeS000G019082P00LogH5 q11EdgeS000G019082P00LogH4 q11EdgeS000G019082P00LogH5_exact hBridge32
theorem q11EdgeS000G019082P00LogH3_exact : hsum (q11EdgeS000G019082P00LogY ^ 2) 3 3 = q11EdgeS000G019082P00LogH3 := by
  have hBridge1 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt2 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge6 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge8 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogH3 = N3.frac (117639442408883957558678365263086066445619667773325) (819871421720969418304319939226686802673348244752479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P00LogH4 = N3.frac (2313193121140128697418204) (20723331271701909140690433) := rfl
  have hInt19 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20723331271701909140690433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117124488817281345472045705603812400381906892107497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31802272853083045357801 : Int) * (2313193121140128697418204 : Int) * (117124488817281345472045705603812400381906892107497 : Int) = (73564798800373155233237094181952294816110809404 : Int) * 5651817619555066129279209 * 20723331271701909140690433 := rfl
  have hBridge23 : ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH4) = N3.frac (73564798800373155233237094181952294816110809404) (117124488817281345472045705603812400381906892107497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117124488817281345472045705603812400381906892107497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (819871421720969418304319939226686802673348244752479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117124488817281345472045705603812400381906892107497 + (73564798800373155233237094181952294816110809404 : Int) * 7) * (819871421720969418304319939226686802673348244752479 : Int) = (117639442408883957558678365263086066445619667773325 : Int) * 7 * 117124488817281345472045705603812400381906892107497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH4)) = N3.frac (117639442408883957558678365263086066445619667773325) (819871421720969418304319939226686802673348244752479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (819871421720969418304319939226686802673348244752479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (819871421720969418304319939226686802673348244752479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117639442408883957558678365263086066445619667773325 : Int) * 819871421720969418304319939226686802673348244752479 = (117639442408883957558678365263086066445619667773325 : Int) * 819871421720969418304319939226686802673348244752479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH4)) = q11EdgeS000G019082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 3 2 q11EdgeS000G019082P00LogH4 q11EdgeS000G019082P00LogH3 q11EdgeS000G019082P00LogH4_exact hBridge32
theorem q11EdgeS000G019082P00LogH2_exact : hsum (q11EdgeS000G019082P00LogY ^ 2) 2 4 = q11EdgeS000G019082P00LogH2 := by
  have hBridge1 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt2 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge6 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge8 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogH2 = N3.frac (4652469755281096499789246614426054517089519250946990997052155089370828200736) (23168818735261185583469185146336242346517045371908056816494134858764429545555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P00LogH3 = N3.frac (117639442408883957558678365263086066445619667773325) (819871421720969418304319939226686802673348244752479) := rfl
  have hInt19 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (819871421720969418304319939226686802673348244752479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4633763747052237116693837029267248469303409074381611363298826971752885909111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31802272853083045357801 : Int) * (117639442408883957558678365263086066445619667773325 : Int) * (4633763747052237116693837029267248469303409074381611363298826971752885909111 : Int) = (3741201645771876619081917031761209557222035313075926750665623523588458325 : Int) * 5651817619555066129279209 * 819871421720969418304319939226686802673348244752479 := rfl
  have hBridge23 : ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH3) = N3.frac (3741201645771876619081917031761209557222035313075926750665623523588458325) (4633763747052237116693837029267248469303409074381611363298826971752885909111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4633763747052237116693837029267248469303409074381611363298826971752885909111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23168818735261185583469185146336242346517045371908056816494134858764429545555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4633763747052237116693837029267248469303409074381611363298826971752885909111 + (3741201645771876619081917031761209557222035313075926750665623523588458325 : Int) * 5) * (23168818735261185583469185146336242346517045371908056816494134858764429545555 : Int) = (4652469755281096499789246614426054517089519250946990997052155089370828200736 : Int) * 5 * 4633763747052237116693837029267248469303409074381611363298826971752885909111 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH3)) = N3.frac (4652469755281096499789246614426054517089519250946990997052155089370828200736) (23168818735261185583469185146336242346517045371908056816494134858764429545555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23168818735261185583469185146336242346517045371908056816494134858764429545555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23168818735261185583469185146336242346517045371908056816494134858764429545555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4652469755281096499789246614426054517089519250946990997052155089370828200736 : Int) * 23168818735261185583469185146336242346517045371908056816494134858764429545555 = (4652469755281096499789246614426054517089519250946990997052155089370828200736 : Int) * 23168818735261185583469185146336242346517045371908056816494134858764429545555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH3)) = q11EdgeS000G019082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 2 3 q11EdgeS000G019082P00LogH3 q11EdgeS000G019082P00LogH2 q11EdgeS000G019082P00LogH3_exact hBridge32
theorem q11EdgeS000G019082P00LogH1_exact : hsum (q11EdgeS000G019082P00LogY ^ 2) 1 5 = q11EdgeS000G019082P00LogH1 := by
  have hBridge1 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt2 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge6 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge8 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogH1 = N3.frac (43796605096673729862225800043947658861062569483558458171038145580937751166822967159003110027364830201) (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P00LogH2 = N3.frac (4652469755281096499789246614426054517089519250946990997052155089370828200736) (23168818735261185583469185146336242346517045371908056816494134858764429545555) := rfl
  have hInt19 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23168818735261185583469185146336242346517045371908056816494134858764429545555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31802272853083045357801 : Int) * (4652469755281096499789246614426054517089519250946990997052155089370828200736 : Int) * (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 : Int) = (147959112598165934614806527395440478450921282230840817722929125199278200494048270979709822171541536 : Int) * 5651817619555066129279209 * 23168818735261185583469185146336242346517045371908056816494134858764429545555 := rfl
  have hBridge23 : ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH2) = N3.frac (147959112598165934614806527395440478450921282230840817722929125199278200494048270979709822171541536) (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 + (147959112598165934614806527395440478450921282230840817722929125199278200494048270979709822171541536 : Int) * 3) * (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 : Int) = (43796605096673729862225800043947658861062569483558458171038145580937751166822967159003110027364830201 : Int) * 3 * 130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH2)) = N3.frac (43796605096673729862225800043947658861062569483558458171038145580937751166822967159003110027364830201) (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43796605096673729862225800043947658861062569483558458171038145580937751166822967159003110027364830201 : Int) * 130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 = (43796605096673729862225800043947658861062569483558458171038145580937751166822967159003110027364830201 : Int) * 130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH2)) = q11EdgeS000G019082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 1 4 q11EdgeS000G019082P00LogH2 q11EdgeS000G019082P00LogH1 q11EdgeS000G019082P00LogH2_exact hBridge32
theorem q11EdgeS000G019082P00LogH0_exact : hsum (q11EdgeS000G019082P00LogY ^ 2) 0 6 = q11EdgeS000G019082P00LogH0 := by
  have hBridge1 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt2 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge6 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge8 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P00LogH0 = N3.frac (741475390912882397328812343693895470116712793302041041919066464983233093500286771078490927290270506025920586973537027815345956) (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P00LogH1 = N3.frac (43796605096673729862225800043947658861062569483558458171038145580937751166822967159003110027364830201) (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995) := rfl
  have hInt19 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31802272853083045357801 : Int) * (43796605096673729862225800043947658861062569483558458171038145580937751166822967159003110027364830201 : Int) * (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 : Int) = (1392831585323145504536441360985208598348978167076030613361152983981632313070911625288432259113980512358911116678205655748001 : Int) * 5651817619555066129279209 * 130945937952226691782832980549656655147834944603982852059945649367215418898986756664070200615579865995 := rfl
  have hBridge23 : ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH1) = N3.frac (1392831585323145504536441360985208598348978167076030613361152983981632313070911625288432259113980512358911116678205655748001) (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 + (1392831585323145504536441360985208598348978167076030613361152983981632313070911625288432259113980512358911116678205655748001 : Int) * 1) * (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 : Int) = (741475390912882397328812343693895470116712793302041041919066464983233093500286771078490927290270506025920586973537027815345956 : Int) * 1 * 740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH1)) = N3.frac (741475390912882397328812343693895470116712793302041041919066464983233093500286771078490927290270506025920586973537027815345956) (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (741475390912882397328812343693895470116712793302041041919066464983233093500286771078490927290270506025920586973537027815345956 : Int) * 740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 = (741475390912882397328812343693895470116712793302041041919066464983233093500286771078490927290270506025920586973537027815345956 : Int) * 740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P00LogY ^ 2) * q11EdgeS000G019082P00LogH1)) = q11EdgeS000G019082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 0 5 q11EdgeS000G019082P00LogH1 q11EdgeS000G019082P00LogH0 q11EdgeS000G019082P00LogH1_exact hBridge32
theorem q11EdgeS000G019082P00LogP0_exact : (q11EdgeS000G019082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P00LogP0 := by
  have hBridge1 : q11EdgeS000G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P00LogP1_exact : (q11EdgeS000G019082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P00LogP1 := by
  have hBridge1 : q11EdgeS000G019082P00LogP1 = N3.frac (31802272853083045357801) (5651817619555066129279209) := rfl
  have hBridge2 : q11EdgeS000G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt4 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge8 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge10 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31802272853083045357801 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 1 * 5651817619555066129279209 := rfl
  have hBridge15 : (q11EdgeS000G019082P00LogP0 * (q11EdgeS000G019082P00LogY ^ 2)) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31802272853083045357801 : Int) * 5651817619555066129279209 = (31802272853083045357801 : Int) * 5651817619555066129279209 := rfl
  have hBridge19 : (q11EdgeS000G019082P00LogP0 * (q11EdgeS000G019082P00LogY ^ 2)) = q11EdgeS000G019082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 0 q11EdgeS000G019082P00LogP0 q11EdgeS000G019082P00LogP1 q11EdgeS000G019082P00LogP0_exact hBridge19
theorem q11EdgeS000G019082P00LogP2_exact : (q11EdgeS000G019082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P00LogP2 := by
  have hBridge1 : q11EdgeS000G019082P00LogP2 = N3.frac (1011384558621942821864931724683958296111555601) (31943042404713094219648828801039745558701879665681) := rfl
  have hBridge2 : q11EdgeS000G019082P00LogP1 = N3.frac (31802272853083045357801) (5651817619555066129279209) := rfl
  have hBridge3 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt4 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge8 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge10 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge9.trans hBridge8
  have hInt11 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31943042404713094219648828801039745558701879665681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31802272853083045357801 : Int) * (31802272853083045357801 : Int) * (31943042404713094219648828801039745558701879665681 : Int) = (1011384558621942821864931724683958296111555601 : Int) * 5651817619555066129279209 * 5651817619555066129279209 := rfl
  have hBridge15 : (q11EdgeS000G019082P00LogP1 * (q11EdgeS000G019082P00LogY ^ 2)) = N3.frac (1011384558621942821864931724683958296111555601) (31943042404713094219648828801039745558701879665681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31943042404713094219648828801039745558701879665681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31943042404713094219648828801039745558701879665681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1011384558621942821864931724683958296111555601 : Int) * 31943042404713094219648828801039745558701879665681 = (1011384558621942821864931724683958296111555601 : Int) * 31943042404713094219648828801039745558701879665681 := rfl
  have hBridge19 : (q11EdgeS000G019082P00LogP1 * (q11EdgeS000G019082P00LogY ^ 2)) = q11EdgeS000G019082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 1 q11EdgeS000G019082P00LogP1 q11EdgeS000G019082P00LogP2 q11EdgeS000G019082P00LogP1_exact hBridge19
theorem q11EdgeS000G019082P00LogP3_exact : (q11EdgeS000G019082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P00LogP3 := by
  have hBridge1 : q11EdgeS000G019082P00LogP3 = N3.frac (32164327692689990086458498721746653786183475489627946094895750593401) (180536249885152095455604040101321368933899054846036806362291959938424126329) := rfl
  have hBridge2 : q11EdgeS000G019082P00LogP2 = N3.frac (1011384558621942821864931724683958296111555601) (31943042404713094219648828801039745558701879665681) := rfl
  have hBridge3 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt4 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge8 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge10 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge9.trans hBridge8
  have hInt11 : (31943042404713094219648828801039745558701879665681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180536249885152095455604040101321368933899054846036806362291959938424126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1011384558621942821864931724683958296111555601 : Int) * (31802272853083045357801 : Int) * (180536249885152095455604040101321368933899054846036806362291959938424126329 : Int) = (32164327692689990086458498721746653786183475489627946094895750593401 : Int) * 31943042404713094219648828801039745558701879665681 * 5651817619555066129279209 := rfl
  have hBridge15 : (q11EdgeS000G019082P00LogP2 * (q11EdgeS000G019082P00LogY ^ 2)) = N3.frac (32164327692689990086458498721746653786183475489627946094895750593401) (180536249885152095455604040101321368933899054846036806362291959938424126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180536249885152095455604040101321368933899054846036806362291959938424126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180536249885152095455604040101321368933899054846036806362291959938424126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32164327692689990086458498721746653786183475489627946094895750593401 : Int) * 180536249885152095455604040101321368933899054846036806362291959938424126329 = (32164327692689990086458498721746653786183475489627946094895750593401 : Int) * 180536249885152095455604040101321368933899054846036806362291959938424126329 := rfl
  have hBridge19 : (q11EdgeS000G019082P00LogP2 * (q11EdgeS000G019082P00LogY ^ 2)) = q11EdgeS000G019082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 2 q11EdgeS000G019082P00LogP2 q11EdgeS000G019082P00LogP3 q11EdgeS000G019082P00LogP2_exact hBridge19
theorem q11EdgeS000G019082P00LogP4_exact : (q11EdgeS000G019082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P00LogP4 := by
  have hBridge1 : q11EdgeS000G019082P00LogP4 = N3.frac (1022898725418902096373086289808639897399217161044333791236120357409394621550876444114471201) (1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761) := rfl
  have hBridge2 : q11EdgeS000G019082P00LogP3 = N3.frac (32164327692689990086458498721746653786183475489627946094895750593401) (180536249885152095455604040101321368933899054846036806362291959938424126329) := rfl
  have hBridge3 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt4 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge8 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge10 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge9.trans hBridge8
  have hInt11 : (180536249885152095455604040101321368933899054846036806362291959938424126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32164327692689990086458498721746653786183475489627946094895750593401 : Int) * (31802272853083045357801 : Int) * (1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761 : Int) = (1022898725418902096373086289808639897399217161044333791236120357409394621550876444114471201 : Int) * 180536249885152095455604040101321368933899054846036806362291959938424126329 * 5651817619555066129279209 := rfl
  have hBridge15 : (q11EdgeS000G019082P00LogP3 * (q11EdgeS000G019082P00LogY ^ 2)) = N3.frac (1022898725418902096373086289808639897399217161044333791236120357409394621550876444114471201) (1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1022898725418902096373086289808639897399217161044333791236120357409394621550876444114471201 : Int) * 1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761 = (1022898725418902096373086289808639897399217161044333791236120357409394621550876444114471201 : Int) * 1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761 := rfl
  have hBridge19 : (q11EdgeS000G019082P00LogP3 * (q11EdgeS000G019082P00LogY ^ 2)) = q11EdgeS000G019082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 3 q11EdgeS000G019082P00LogP3 q11EdgeS000G019082P00LogP4 q11EdgeS000G019082P00LogP3_exact hBridge19
theorem q11EdgeS000G019082P00LogP5_exact : (q11EdgeS000G019082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P00LogP5 := by
  have hBridge1 : q11EdgeS000G019082P00LogP5 = N3.frac (32530504366842798183197191452409691109235635304232627576975265893998326433267809874804316619839235294488955189001) (5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049) := rfl
  have hBridge2 : q11EdgeS000G019082P00LogP4 = N3.frac (1022898725418902096373086289808639897399217161044333791236120357409394621550876444114471201) (1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761) := rfl
  have hBridge3 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt4 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge8 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge10 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge9.trans hBridge8
  have hInt11 : (1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1022898725418902096373086289808639897399217161044333791236120357409394621550876444114471201 : Int) * (31802272853083045357801 : Int) * (5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049 : Int) = (32530504366842798183197191452409691109235635304232627576975265893998326433267809874804316619839235294488955189001 : Int) * 1020357958069298897009088160127194715437674893018048197869706358705574692719377324655092472329193761 * 5651817619555066129279209 := rfl
  have hBridge15 : (q11EdgeS000G019082P00LogP4 * (q11EdgeS000G019082P00LogY ^ 2)) = N3.frac (32530504366842798183197191452409691109235635304232627576975265893998326433267809874804316619839235294488955189001) (5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32530504366842798183197191452409691109235635304232627576975265893998326433267809874804316619839235294488955189001 : Int) * 5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049 = (32530504366842798183197191452409691109235635304232627576975265893998326433267809874804316619839235294488955189001 : Int) * 5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049 := rfl
  have hBridge19 : (q11EdgeS000G019082P00LogP4 * (q11EdgeS000G019082P00LogY ^ 2)) = q11EdgeS000G019082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 4 q11EdgeS000G019082P00LogP4 q11EdgeS000G019082P00LogP5 q11EdgeS000G019082P00LogP4_exact hBridge19
theorem q11EdgeS000G019082P00LogP6_exact : (q11EdgeS000G019082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P00LogP6 := by
  have hBridge1 : q11EdgeS000G019082P00LogP6 = N3.frac (1034543975922744181354641215608656004507663563877812049897559212440028042981639389217400568547038799318759400305629049376966243624746801) (32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241) := rfl
  have hBridge2 : q11EdgeS000G019082P00LogP5 = N3.frac (32530504366842798183197191452409691109235635304232627576975265893998326433267809874804316619839235294488955189001) (5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049) := rfl
  have hBridge3 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hInt4 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge8 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge10 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge9.trans hBridge8
  have hInt11 : (5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32530504366842798183197191452409691109235635304232627576975265893998326433267809874804316619839235294488955189001 : Int) * (31802272853083045357801 : Int) * (32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241 : Int) = (1034543975922744181354641215608656004507663563877812049897559212440028042981639389217400568547038799318759400305629049376966243624746801 : Int) * 5766877085669292871357994044152547492350886871181545542641859574020141256004279424310668792450570328677103967715783029815049 * 5651817619555066129279209 := rfl
  have hBridge15 : (q11EdgeS000G019082P00LogP5 * (q11EdgeS000G019082P00LogY ^ 2)) = N3.frac (1034543975922744181354641215608656004507663563877812049897559212440028042981639389217400568547038799318759400305629049376966243624746801) (32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034543975922744181354641215608656004507663563877812049897559212440028042981639389217400568547038799318759400305629049376966243624746801 : Int) * 32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241 = (1034543975922744181354641215608656004507663563877812049897559212440028042981639389217400568547038799318759400305629049376966243624746801 : Int) * 32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241 := rfl
  have hBridge19 : (q11EdgeS000G019082P00LogP5 * (q11EdgeS000G019082P00LogY ^ 2)) = q11EdgeS000G019082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00LogY ^ 2) 5 q11EdgeS000G019082P00LogP5 q11EdgeS000G019082P00LogP6 q11EdgeS000G019082P00LogP5_exact hBridge19
def q11EdgeS000G019082P00LogPositive : QI := ⟨((1689511966037 : Rat) / 1099511627776), ((1689511966039 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082P00LogPositive_exact : logPos q11EdgeS000G019082P00LogArgument q11EdgeS000G019082P00LogK = q11EdgeS000G019082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P00LogArgument q11EdgeS000G019082P00LogK q11EdgeS000G019082P00LogDown q11EdgeS000G019082P00LogUp q11EdgeS000G019082P00LogY q11EdgeS000G019082P00LogH0 q11EdgeS000G019082P00LogP6 q11EdgeS000G019082P00LogPositive
    q11EdgeS000G019082P00LogDown_exact q11EdgeS000G019082P00LogUp_exact q11EdgeS000G019082P00LogY_exact q11EdgeS000G019082P00LogH0_exact q11EdgeS000G019082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P00LogDown = N3.frac (1277843545427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P00LogUp = N3.frac (319460886357) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G019082P00LogY = N3.frac (178331917651) (2377355173203) := rfl
  have hBridge7 : q11EdgeS000G019082P00LogH0 = N3.frac (741475390912882397328812343693895470116712793302041041919066464983233093500286771078490927290270506025920586973537027815345956) (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955) := rfl
  have hBridge8 : q11EdgeS000G019082P00LogP6 = N3.frac (1034543975922744181354641215608656004507663563877812049897559212440028042981639389217400568547038799318759400305629049376966243624746801) (32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277843545427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277843545426 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377355173203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377355173202 rfl
  have hInt15 : (0 : Int) * 2377355173203 ≤ (178331917651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178331917651 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G019082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178331917651 : Int) * (741475390912882397328812343693895470116712793302041041919066464983233093500286771078490927290270506025920586973537027815345956 : Int) * (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 : Int) = (132228728352519177395489225245252076128255557213957767457733199840185599125831123804854132502879148454128569387630388560565571459467869356 : Int) * 2377355173203 * 740082559327559251824275902332910261518363815134965011305705311999251461187215859453202495031156525513561675856858822159597955 := rfl
  have hBridge21 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0) = N3.frac (132228728352519177395489225245252076128255557213957767457733199840185599125831123804854132502879148454128569387630388560565571459467869356) (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (132228728352519177395489225245252076128255557213957767457733199840185599125831123804854132502879148454128569387630388560565571459467869356 : Int) * (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 : Int) = (264457456705038354790978450490504152256511114427915534915466399680371198251662247609708265005758296908257138775260777121131142918935738712 : Int) * 1 * 1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) = N3.frac (264457456705038354790978450490504152256511114427915534915466399680371198251662247609708265005758296908257138775260777121131142918935738712) (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77485939571290487983272581119607753446020550300633751499393458306451349273924149499154023906588428728790659760410826900871219077900889653196736580602579420989923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178331917651 : Int) * (1034543975922744181354641215608656004507663563877812049897559212440028042981639389217400568547038799318759400305629049376966243624746801 : Int) * (77485939571290487983272581119607753446020550300633751499393458306451349273924149499154023906588428728790659760410826900871219077900889653196736580602579420989923 : Int) = (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451 : Int) * 2377355173203 * 32593337522594079999583630947723046161614813929961294963649638660378018588082215734524297818279757844024877185683258793480042429833617898346951016241 := rfl
  have hBridge31 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) = N3.frac (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451) (77485939571290487983272581119607753446020550300633751499393458306451349273924149499154023906588428728790659760410826900871219077900889653196736580602579420989923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377355173203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178331917651 : Int) * (178331917651 : Int) * (5651817619555066129279209 : Int) = (31802272853083045357801 : Int) * 2377355173203 * 2377355173203 := rfl
  have hBridge36 : (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) = N3.frac (31802272853083045357801) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G019082P00LogY ^ 2) = (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogY) := pow_two q11EdgeS000G019082P00LogY
  have hBridge38 : (q11EdgeS000G019082P00LogY ^ 2) = N3.frac (31802272853083045357801) (5651817619555066129279209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5651817619555066129279209 - (31802272853083045357801 : Int) * 1) * (5651817619555066129279209 : Int) = (5620015346701983083921408 : Int) * 1 * 5651817619555066129279209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2)) = N3.frac (5620015346701983083921408) (5651817619555066129279209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77485939571290487983272581119607753446020550300633751499393458306451349273924149499154023906588428728790659760410826900871219077900889653196736580602579420989923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5651817619555066129279209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77049933111351379255694111602302371066095414721551560757041023330439040813246972729595978839674499514310697049509676249223359285173052887696674093844368904421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5620015346701983083921408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451 : Int) * 5651817619555066129279209 * (77049933111351379255694111602302371066095414721551560757041023330439040813246972729595978839674499514310697049509676249223359285173052887696674093844368904421376 : Int) = (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451 : Int) * 77485939571290487983272581119607753446020550300633751499393458306451349273924149499154023906588428728790659760410826900871219077900889653196736580602579420989923 * (5620015346701983083921408 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))) = N3.frac (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451) (77049933111351379255694111602302371066095414721551560757041023330439040813246972729595978839674499514310697049509676249223359285173052887696674093844368904421376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77049933111351379255694111602302371066095414721551560757041023330439040813246972729595978839674499514310697049509676249223359285173052887696674093844368904421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451 : Int) * (38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688 : Int) = (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451 : Int) * 1 * 77049933111351379255694111602302371066095414721551560757041023330439040813246972729595978839674499514310697049509676249223359285173052887696674093844368904421376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2)))) = N3.frac (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451) (38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G019082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G019082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G019082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G019082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((319460886357 : Int) * 1099511627776 - (1277843545427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G019082P00LogUp - q11EdgeS000G019082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277843545427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277843545427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277843545427 : Int) = (1 : Int) * 1099511627776 * (1277843545427 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G019082P00LogUp - q11EdgeS000G019082P00LogDown) / q11EdgeS000G019082P00LogDown) = N3.frac (1) (1277843545427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((264457456705038354790978450490504152256511114427915534915466399680371198251662247609708265005758296908257138775260777121131142918935738712 : Int) * 38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688 - (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451 : Int) * 1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865) * (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) = (2229382447848065186200278436180840523961716645208294389576205280110775781957519562131955915133190391019200485359902196023987990940273487818241907507023687138206109 : Int) * 1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 * 38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) = N3.frac (2229382447848065186200278436180840523961716645208294389576205280110775781957519562131955915133190391019200485359902196023987990940273487818241907507023687138206109) (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G019082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2229382447848065186200278436180840523961716645208294389576205280110775781957519562131955915133190391019200485359902196023987990940273487818241907507023687138206109 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880) * (1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 : Int) = (2173524460674029798656873981040176625575515240157730088793738275548820698983608144817476812936639791290111144994325818844534246147971879432663496971881568565775588486610914536717 : Int) * 14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) + ((q11EdgeS000G019082P00LogK : Rat) * L2.lo)) = N3.frac (2173524460674029798656873981040176625575515240157730088793738275548820698983608144817476812936639791290111144994325818844534246147971879432663496971881568565775588486610914536717) (1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((264457456705038354790978450490504152256511114427915534915466399680371198251662247609708265005758296908257138775260777121131142918935738712 : Int) * 38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688 + (184492211120592942087275286888573378438647343471871156708387032458751495737132404062895415526411103880014916274785583865246557014295150261657684451 : Int) * 1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865) * (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) = (2229382447848207245202841292746247725932620846709692148030678620901441239972512800783673507084318820489155821909889807509519575839849727667142914772725163555233379 : Int) * 1759439101014689148331946531510714986539045833495352617274019905190057611717084391559716722447826868593697106432105548590749570817869599865 * 38524966555675689627847055801151185533047707360775780378520511665219520406623486364797989419837249757155348524754838124611679642586526443848337046922184452210688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) = N3.frac (2229382447848207245202841292746247725932620846709692148030678620901441239972512800783673507084318820489155821909889807509519575839849727667142914772725163555233379) (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277843545427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2229382447848207245202841292746247725932620846709692148030678620901441239972512800783673507084318820489155821909889807509519575839849727667142914772725163555233379 : Int) * 1277843545427 + (1 : Int) * 14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880) * (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) = (2229382447859814387702417710498862335808884507777103013308488695821141597343256073395535129662834340623204168227017516054321968787998066807938489920981595194334819 : Int) * 14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 * 1277843545427 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) + ((q11EdgeS000G019082P00LogUp - q11EdgeS000G019082P00LogDown) / q11EdgeS000G019082P00LogDown)) = N3.frac (2229382447859814387702417710498862335808884507777103013308488695821141597343256073395535129662834340623204168227017516054321968787998066807938489920981595194334819) (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G019082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2229382447859814387702417710498862335808884507777103013308488695821141597343256073395535129662834340623204168227017516054321968787998066807938489920981595194334819 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880) * (1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 : Int) = (2173524460675150289830790177726529554963619688050462235685592576083847551236301064095220938802837762071904561467751684241352750120195714838551823210394516927925011086988005184243 : Int) * 14832112123935140506721116483443206430223367333898675445730396991109515356550042250447225926637341156504809182030612677975496662395812680881609763065041014101114880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) + ((q11EdgeS000G019082P00LogUp - q11EdgeS000G019082P00LogDown) / q11EdgeS000G019082P00LogDown)) + ((q11EdgeS000G019082P00LogK : Rat) * L2.hi)) = N3.frac (2173524460675150289830790177726529554963619688050462235685592576083847551236301064095220938802837762071904561467751684241352750120195714838551823210394516927925011086988005184243) (1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689511966037 : Int) * 1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 ≤ (2173524460674029798656873981040176625575515240157730088793738275548820698983608144817476812936639791290111144994325818844534246147971879432663496971881568565775588486610914536717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953417942183726279772578311622844561193118556164278074845977734049665833638369679370825003323584863556154082653266976706747315676717661024535579589001842981891023833729589051392 rfl
  have hInt114 : (2173524460674029798656873981040176625575515240157730088793738275548820698983608144817476812936639791290111144994325818844534246147971879432663496971881568565775588486610914536717 : Int) * 1099511627776 < ((1689511966037 : Int)+1) * 1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461082496881743510373402187973103317665768862000802514994949103023614058000390148285656351069166940462325186568097299986167328793097848855683857348811058906108976166270410948607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) + ((q11EdgeS000G019082P00LogK : Rat) * L2.lo))) = N3.frac (1689511966037) 1099511627776 := root129_rdn_cert (1689511966037 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689511966039 : Int)-1) * 1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 < (2173524460675150289830790177726529554963619688050462235685592576083847551236301064095220938802837762071904561467751684241352750120195714838551823210394516927925011086988005184243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770910577659495020849484528367605835977927007025058501298332921204230096541423932079900479488599710794441523149288174150783828961077388927819217971133730573028713114147716333567 rfl
  have hInt118 : (2173524460675150289830790177726529554963619688050462235685592576083847551236301064095220938802837762071904561467751684241352750120195714838551823210394516927925011086988005184243 : Int) * 1099511627776 ≤ (1689511966039 : Int) * 1414500439065469790145980499595947878858887418165080589840926837073279891638759827656481354392751804018479269221364276692914644469815509880219436937812901888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643589861405974769296495971228342042880960411140022088542593915869049795097335895576580874904152093224037746072076102542130815508738120952400218966679171314971286885852283666432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) + ((q11EdgeS000G019082P00LogUp - q11EdgeS000G019082P00LogDown) / q11EdgeS000G019082P00LogDown)) + ((q11EdgeS000G019082P00LogK : Rat) * L2.hi))) = N3.frac (1689511966039) 1099511627776 := root129_rup_cert (1689511966039 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G019082P00LogPositive.lo = N3.frac (1689511966037) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G019082P00LogPositive.hi = N3.frac (1689511966039) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689511966037 : Int) * 1099511627776 = (1689511966037 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) + ((q11EdgeS000G019082P00LogK : Rat) * L2.lo))) = q11EdgeS000G019082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689511966039 : Int) * 1099511627776 = (1689511966039 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P00LogY * q11EdgeS000G019082P00LogP6) / ((1 : Rat) - (q11EdgeS000G019082P00LogY ^ 2))))) + ((q11EdgeS000G019082P00LogUp - q11EdgeS000G019082P00LogDown) / q11EdgeS000G019082P00LogDown)) + ((q11EdgeS000G019082P00LogK : Rat) * L2.hi))) = q11EdgeS000G019082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G019082P00LogValue : QI := ⟨((1689511966037 : Rat) / 1099511627776), ((1689511966039 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082P00LogValue_exact : logI q11EdgeS000G019082P00LogArgument = q11EdgeS000G019082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P00LogArgument q11EdgeS000G019082P00LogK q11EdgeS000G019082P00LogPositive q11EdgeS000G019082P00LogValue q11EdgeS000G019082P00LogK_exact q11EdgeS000G019082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P00LogArgument = N3.frac (454184380626730929925662450558479469759601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (454184380626730929925662450558479469759601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454184380626730929925662450558479469759600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P00LogPositive.lo = N3.frac (1689511966037) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082P00LogPositive.hi = N3.frac (1689511966039) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082P00LogValue.lo = N3.frac (1689511966037) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082P00LogValue.hi = N3.frac (1689511966039) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689511966037 : Int) * 1099511627776 = (1689511966037 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082P00LogPositive.lo = q11EdgeS000G019082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689511966039 : Int) * 1099511627776 = (1689511966039 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082P00LogPositive.hi = q11EdgeS000G019082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P00AtanMagnitude : Rat := ((673847020435662328551 : Rat) / 10703909412500000000)
def q11EdgeS000G019082P00AtanReduced : Rat := ((10703909412500000000 : Rat) / 673847020435662328551)
def q11EdgeS000G019082P00AtanRatio : Rat := ((10703909412500000000 : Rat) / 673847020435662328551)
def q11EdgeS000G019082P00AtanDown : Rat := ((17465496625 : Rat) / 1099511627776)
def q11EdgeS000G019082P00AtanUp : Rat := ((8732748313 : Rat) / 549755813888)
def q11EdgeS000G019082P00AtanIndex : Nat := 0
theorem q11EdgeS000G019082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P00AtanArgument = q11EdgeS000G019082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P00AtanArgument = N3.frac (673847020435662328551) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (673847020435662328551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673847020435662328551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P00AtanMagnitude = N3.frac (673847020435662328551) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673847020435662328551 : Int) * 10703909412500000000 = (673847020435662328551 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082P00AtanArgument = q11EdgeS000G019082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P00AtanMagnitude = q11EdgeS000G019082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P00AtanMagnitude = N3.frac (673847020435662328551) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (673847020435662328551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663143111023162328550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (673847020435662328551 : Int) = (10703909412500000000 : Int) * 1 * (673847020435662328551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P00AtanMagnitude) = N3.frac (10703909412500000000) (673847020435662328551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P00AtanReduced = N3.frac (10703909412500000000) (673847020435662328551) := rfl
  have hInt14 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 673847020435662328551 = (10703909412500000000 : Int) * 673847020435662328551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P00AtanMagnitude) = q11EdgeS000G019082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P00AtanIndex_exact : atIdx q11EdgeS000G019082P00AtanReduced = q11EdgeS000G019082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P00AtanReduced = N3.frac (10703909412500000000) (673847020435662328551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673847020435662328551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673847020435662328550 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 673847020435662328551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588215745135662328550 rfl
  have hBridge13 : q11EdgeS000G019082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P00AtanIndex]
theorem q11EdgeS000G019082P00AtanRatio_exact : (q11EdgeS000G019082P00AtanReduced - (q11EdgeS000G019082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P00AtanReduced * ((q11EdgeS000G019082P00AtanIndex : Rat) / 4)) = q11EdgeS000G019082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P00AtanReduced = N3.frac (10703909412500000000) (673847020435662328551) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 673847020435662328551) * (673847020435662328551 : Int) = (10703909412500000000 : Int) * 673847020435662328551 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P00AtanReduced - ((q11EdgeS000G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (673847020435662328551) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673847020435662328551 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P00AtanReduced * ((q11EdgeS000G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P00AtanReduced * ((q11EdgeS000G019082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (673847020435662328551 : Int) = (10703909412500000000 : Int) * 673847020435662328551 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P00AtanReduced - ((q11EdgeS000G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P00AtanReduced * ((q11EdgeS000G019082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (673847020435662328551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P00AtanRatio = N3.frac (10703909412500000000) (673847020435662328551) := rfl
  have hInt35 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673847020435662328551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 673847020435662328551 = (10703909412500000000 : Int) * 673847020435662328551 := rfl
  have hBridge38 : ((q11EdgeS000G019082P00AtanReduced - ((q11EdgeS000G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P00AtanReduced * ((q11EdgeS000G019082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P00AtanDown_exact : rdn q11EdgeS000G019082P00AtanRatio = q11EdgeS000G019082P00AtanDown := by
  have hBridge1 : q11EdgeS000G019082P00AtanRatio = N3.frac (10703909412500000000) (673847020435662328551) := rfl
  have hInt2 : 0 < (673847020435662328551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17465496625 : Int) * 673847020435662328551 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519356412652868359625 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((17465496625 : Int)+1) * 673847020435662328551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154490607782793968925 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P00AtanRatio) = N3.frac (17465496625) 1099511627776 := root129_rdn_cert (17465496625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17465496625 : Int) * 1099511627776 = (17465496625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P00AtanRatio) = q11EdgeS000G019082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P00AtanUp_exact : rup q11EdgeS000G019082P00AtanRatio = q11EdgeS000G019082P00AtanUp := by
  have hBridge1 : q11EdgeS000G019082P00AtanRatio = N3.frac (10703909412500000000) (673847020435662328551) := rfl
  have hInt2 : 0 < (673847020435662328551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17465496626 : Int)-1) * 673847020435662328551 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519356412652868359624 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (17465496626 : Int) * 673847020435662328551 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154490607782793968926 rfl
  have hBridge5 : (rup q11EdgeS000G019082P00AtanRatio) = N3.frac (17465496626) 1099511627776 := root129_rup_cert (17465496626 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P00AtanUp = N3.frac (8732748313) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17465496626 : Int) * 549755813888 = (8732748313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P00AtanRatio) = q11EdgeS000G019082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P00AtanH0 : Rat := ((1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G019082P00AtanH1 : Rat := ((493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G019082P00AtanH2 : Rat := ((1224204377460248930325870889643882525443396435932185199409043859296467457893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G019082P00AtanH3 : Rat := ((144660272279102712441545438704242640638850586863999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G019082P00AtanH4 : Rat := ((13295438623609699944252311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G019082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P00AtanP1 : Rat := ((305043572357886390625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082P00AtanP2 : Rat := ((93051581036861070060957293594590087890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082P00AtanP3 : Rat := ((28384786693033458958368574021237734822786473894077301025390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082P00AtanP4 : Rat := ((8658596733459522694406423570954363586420488000712014695926532774031162261962890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082P00AtanP5 : Rat := ((2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082P00AtanP6 : Rat := ((805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082P00AtanH6_exact : hsum (-q11EdgeS000G019082P00AtanDown ^ 2) 6 0 = q11EdgeS000G019082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge8 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (-305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P00AtanH5_exact : hsum (-q11EdgeS000G019082P00AtanDown ^ 2) 5 1 = q11EdgeS000G019082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge8 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (-305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-305043572357886390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH6)) = q11EdgeS000G019082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P00AtanDown ^ 2) 5 0 q11EdgeS000G019082P00AtanH6 q11EdgeS000G019082P00AtanH5 q11EdgeS000G019082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8505b2e3b264ec3e : q11EdgeS000G019082P00AtanH4 = N3.frac (13295438623609699944252311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanH4_exact : hsum (-q11EdgeS000G019082P00AtanDown ^ 2) 4 2 = q11EdgeS000G019082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge8 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (-305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P00AtanH4 = N3.frac (13295438623609699944252311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8505b2e3b264ec3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-305043572357886390625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-305043572357886390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH5) = N3.frac (-305043572357886390625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-305043572357886390625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295438623609699944252311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH5)) = N3.frac (13295438623609699944252311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295438623609699944252311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295438623609699944252311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH5)) = q11EdgeS000G019082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P00AtanDown ^ 2) 4 1 q11EdgeS000G019082P00AtanH5 q11EdgeS000G019082P00AtanH4 q11EdgeS000G019082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_12ed27b12b3e0a1f : q11EdgeS000G019082P00AtanH3 = N3.frac (144660272279102712441545438704242640638850586863999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanH3_exact : hsum (-q11EdgeS000G019082P00AtanDown ^ 2) 3 3 = q11EdgeS000G019082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge8 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (-305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P00AtanH3 = N3.frac (144660272279102712441545438704242640638850586863999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12ed27b12b3e0a1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P00AtanH4 = N3.frac (13295438623609699944252311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8505b2e3b264ec3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-305043572357886390625 : Int) * (13295438623609699944252311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4055688093810922945622819238482615298104984375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH4) = N3.frac (-4055688093810922945622819238482615298104984375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4055688093810922945622819238482615298104984375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144660272279102712441545438704242640638850586863999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH4)) = N3.frac (144660272279102712441545438704242640638850586863999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144660272279102712441545438704242640638850586863999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144660272279102712441545438704242640638850586863999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH4)) = q11EdgeS000G019082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P00AtanDown ^ 2) 3 2 q11EdgeS000G019082P00AtanH4 q11EdgeS000G019082P00AtanH3 q11EdgeS000G019082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_85dd5396c289ce9f : q11EdgeS000G019082P00AtanH2 = N3.frac (1224204377460248930325870889643882525443396435932185199409043859296467457893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanH2_exact : hsum (-q11EdgeS000G019082P00AtanDown ^ 2) 2 4 = q11EdgeS000G019082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge8 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (-305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P00AtanH2 = N3.frac (1224204377460248930325870889643882525443396435932185199409043859296467457893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85dd5396c289ce9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P00AtanH3 = N3.frac (144660272279102712441545438704242640638850586863999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12ed27b12b3e0a1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-305043572357886390625 : Int) * (144660272279102712441545438704242640638850586863999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-44127686234282015070855674192001205009980920523747713845847639863609375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH3) = N3.frac (-44127686234282015070855674192001205009980920523747713845847639863609375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-44127686234282015070855674192001205009980920523747713845847639863609375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224204377460248930325870889643882525443396435932185199409043859296467457893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH3)) = N3.frac (1224204377460248930325870889643882525443396435932185199409043859296467457893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224204377460248930325870889643882525443396435932185199409043859296467457893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224204377460248930325870889643882525443396435932185199409043859296467457893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH3)) = q11EdgeS000G019082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P00AtanDown ^ 2) 2 3 q11EdgeS000G019082P00AtanH3 q11EdgeS000G019082P00AtanH2 q11EdgeS000G019082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_869240aec1807bdc : q11EdgeS000G019082P00AtanH1 = N3.frac (493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanH1_exact : hsum (-q11EdgeS000G019082P00AtanDown ^ 2) 1 5 = q11EdgeS000G019082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge8 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (-305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P00AtanH1 = N3.frac (493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_869240aec1807bdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P00AtanH2 = N3.frac (1224204377460248930325870889643882525443396435932185199409043859296467457893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85dd5396c289ce9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-305043572357886390625 : Int) * (1224204377460248930325870889643882525443396435932185199409043859296467457893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-74687135319327341550471274855226154252808268254253960238005169246001686024674680822818987490625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH2) = N3.frac (-74687135319327341550471274855226154252808268254253960238005169246001686024674680822818987490625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-74687135319327341550471274855226154252808268254253960238005169246001686024674680822818987490625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH2)) = N3.frac (493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH2)) = q11EdgeS000G019082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P00AtanDown ^ 2) 1 4 q11EdgeS000G019082P00AtanH2 q11EdgeS000G019082P00AtanH1 q11EdgeS000G019082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_697a72a6c90cce51 : q11EdgeS000G019082P00AtanH0 = N3.frac (1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanH0_exact : hsum (-q11EdgeS000G019082P00AtanDown ^ 2) 0 6 = q11EdgeS000G019082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge8 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (-305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P00AtanH0 = N3.frac (1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_697a72a6c90cce51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P00AtanH1 = N3.frac (493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_869240aec1807bdc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-305043572357886390625 : Int) * (493338318162410901691699542850311312318971936396132535897528606237686754969303292374481423094858431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-150489682953293367627929991456420079934447243069477040763079295500420206497017600242604912927331152994087932865940609375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH1) = N3.frac (-150489682953293367627929991456420079934447243069477040763079295500420206497017600242604912927331152994087932865940609375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-150489682953293367627929991456420079934447243069477040763079295500420206497017600242604912927331152994087932865940609375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH1)) = N3.frac (1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P00AtanDown ^ 2)) * q11EdgeS000G019082P00AtanH1)) = q11EdgeS000G019082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P00AtanDown ^ 2) 0 5 q11EdgeS000G019082P00AtanH1 q11EdgeS000G019082P00AtanH0 q11EdgeS000G019082P00AtanH1_exact hBridge33
theorem q11EdgeS000G019082P00AtanP0_exact : (q11EdgeS000G019082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_61bc7ad49c93a5cb : q11EdgeS000G019082P00AtanP1 = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanP1_exact : (q11EdgeS000G019082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P00AtanP1 = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61bc7ad49c93a5cb
  have hBridge2 : q11EdgeS000G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge10 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (305043572357886390625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P00AtanP0 * (q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305043572357886390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (305043572357886390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P00AtanP0 * (q11EdgeS000G019082P00AtanDown ^ 2)) = q11EdgeS000G019082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00AtanDown ^ 2) 0 q11EdgeS000G019082P00AtanP0 q11EdgeS000G019082P00AtanP1 q11EdgeS000G019082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9289eaddcf49f3a3 : q11EdgeS000G019082P00AtanP2 = N3.frac (93051581036861070060957293594590087890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanP2_exact : (q11EdgeS000G019082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P00AtanP2 = N3.frac (93051581036861070060957293594590087890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9289eaddcf49f3a3
  have hBridge2 : q11EdgeS000G019082P00AtanP1 = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61bc7ad49c93a5cb
  have hBridge3 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge10 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305043572357886390625 : Int) * (305043572357886390625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (93051581036861070060957293594590087890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P00AtanP1 * (q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (93051581036861070060957293594590087890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93051581036861070060957293594590087890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (93051581036861070060957293594590087890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P00AtanP1 * (q11EdgeS000G019082P00AtanDown ^ 2)) = q11EdgeS000G019082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00AtanDown ^ 2) 1 q11EdgeS000G019082P00AtanP1 q11EdgeS000G019082P00AtanP2 q11EdgeS000G019082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_79a17e355e447521 : q11EdgeS000G019082P00AtanP3 = N3.frac (28384786693033458958368574021237734822786473894077301025390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanP3_exact : (q11EdgeS000G019082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P00AtanP3 = N3.frac (28384786693033458958368574021237734822786473894077301025390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79a17e355e447521
  have hBridge2 : q11EdgeS000G019082P00AtanP2 = N3.frac (93051581036861070060957293594590087890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9289eaddcf49f3a3
  have hBridge3 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge10 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93051581036861070060957293594590087890625 : Int) * (305043572357886390625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28384786693033458958368574021237734822786473894077301025390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P00AtanP2 * (q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (28384786693033458958368574021237734822786473894077301025390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28384786693033458958368574021237734822786473894077301025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28384786693033458958368574021237734822786473894077301025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P00AtanP2 * (q11EdgeS000G019082P00AtanDown ^ 2)) = q11EdgeS000G019082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00AtanDown ^ 2) 2 q11EdgeS000G019082P00AtanP2 q11EdgeS000G019082P00AtanP3 q11EdgeS000G019082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_222dd9915e816f1f : q11EdgeS000G019082P00AtanP4 = N3.frac (8658596733459522694406423570954363586420488000712014695926532774031162261962890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanP4_exact : (q11EdgeS000G019082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P00AtanP4 = N3.frac (8658596733459522694406423570954363586420488000712014695926532774031162261962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_222dd9915e816f1f
  have hBridge2 : q11EdgeS000G019082P00AtanP3 = N3.frac (28384786693033458958368574021237734822786473894077301025390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79a17e355e447521
  have hBridge3 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge10 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28384786693033458958368574021237734822786473894077301025390625 : Int) * (305043572357886390625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8658596733459522694406423570954363586420488000712014695926532774031162261962890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P00AtanP3 * (q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (8658596733459522694406423570954363586420488000712014695926532774031162261962890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8658596733459522694406423570954363586420488000712014695926532774031162261962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8658596733459522694406423570954363586420488000712014695926532774031162261962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P00AtanP3 * (q11EdgeS000G019082P00AtanDown ^ 2)) = q11EdgeS000G019082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00AtanDown ^ 2) 3 q11EdgeS000G019082P00AtanP3 q11EdgeS000G019082P00AtanP4 q11EdgeS000G019082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1083e21d486c327a : q11EdgeS000G019082P00AtanP5 = N3.frac (2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanP5_exact : (q11EdgeS000G019082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P00AtanP5 = N3.frac (2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1083e21d486c327a
  have hBridge2 : q11EdgeS000G019082P00AtanP4 = N3.frac (8658596733459522694406423570954363586420488000712014695926532774031162261962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_222dd9915e816f1f
  have hBridge3 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge10 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8658596733459522694406423570954363586420488000712014695926532774031162261962890625 : Int) * (305043572357886390625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P00AtanP4 * (q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P00AtanP4 * (q11EdgeS000G019082P00AtanDown ^ 2)) = q11EdgeS000G019082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00AtanDown ^ 2) 4 q11EdgeS000G019082P00AtanP4 q11EdgeS000G019082P00AtanP5 q11EdgeS000G019082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3a222a539851964 : q11EdgeS000G019082P00AtanP6 = N3.frac (805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanP6_exact : (q11EdgeS000G019082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P00AtanP6 = N3.frac (805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d3a222a539851964
  have hBridge2 : q11EdgeS000G019082P00AtanP5 = N3.frac (2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1083e21d486c327a
  have hBridge3 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17465496625 : Int) * (17465496625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305043572357886390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P00AtanDown ^ 2) = (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanDown) := pow_two q11EdgeS000G019082P00AtanDown
  have hBridge10 : (q11EdgeS000G019082P00AtanDown ^ 2) = N3.frac (305043572357886390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2641249279180818652932043612465304326012217124258290220287868776562638280369541280902922153472900390625 : Int) * (305043572357886390625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P00AtanP5 * (q11EdgeS000G019082P00AtanDown ^ 2)) = N3.frac (805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P00AtanP5 * (q11EdgeS000G019082P00AtanDown ^ 2)) = q11EdgeS000G019082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P00AtanDown ^ 2) 5 q11EdgeS000G019082P00AtanP5 q11EdgeS000G019082P00AtanP6 q11EdgeS000G019082P00AtanP5_exact hBridge19
def q11EdgeS000G019082P00AtanSeries : QI := ⟨((491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Rat) / (9009 * 2 ^ 520)), ((491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G019082P00AtanShifted : QI := ⟨((491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Rat) / (9009 * 2 ^ 520)), ((491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G019082P00AtanPositive : QI := ⟨((4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G019082P00AtanValue : QI := ⟨((854822399165 : Rat) / 549755813888), ((427411199583 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e4d322772451a5b5 : q11EdgeS000G019082P00AtanSeries.lo = N3.frac (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b7b90f627511bed : q11EdgeS000G019082P00AtanSeries.hi = N3.frac (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanSeries_exact : atser q11EdgeS000G019082P00AtanRatio = q11EdgeS000G019082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P00AtanRatio q11EdgeS000G019082P00AtanDown q11EdgeS000G019082P00AtanUp q11EdgeS000G019082P00AtanH0 q11EdgeS000G019082P00AtanP6 q11EdgeS000G019082P00AtanSeries
    q11EdgeS000G019082P00AtanDown_exact q11EdgeS000G019082P00AtanUp_exact q11EdgeS000G019082P00AtanH0_exact q11EdgeS000G019082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P00AtanDown = N3.frac (17465496625) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P00AtanUp = N3.frac (8732748313) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082P00AtanH0 = N3.frac (1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_697a72a6c90cce51
  have hBridge7 : q11EdgeS000G019082P00AtanP6 = N3.frac (805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d3a222a539851964
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17465496625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17465496625 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (17465496625 : Int) * (1789348675831274359263924056206630808830551667187582417350883854787168381851173930278101624910208186032086810244248072300193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (31251863258679341391173103087933220694251020340152843952151203406552279466528389531560169241276257001190784326027930132421776828348625 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanH0) = N3.frac (31251863258679341391173103087933220694251020340152843952151203406552279466528389531560169241276257001190784326027930132421776828348625) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17465496625 : Int) * (805696115609009327041525001236723819544113250502027385663894977042498567705499560716994679142591790878213942050933837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14071882787944762221037276143953120696304819015260938859970331105890211215827736571641653148707894817336151390918530523777008056640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanP6) = N3.frac (14071882787944762221037276143953120696304819015260938859970331105890211215827736571641653148707894817336151390918530523777008056640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14071882787944762221037276143953120696304819015260938859970331105890211215827736571641653148707894817336151390918530523777008056640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14071882787944762221037276143953120696304819015260938859970331105890211215827736571641653148707894817336151390918530523777008056640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanP6) / (13 : Rat)) = N3.frac (14071882787944762221037276143953120696304819015260938859970331105890211215827736571641653148707894817336151390918530523777008056640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((31251863258679341391173103087933220694251020340152843952151203406552279466528389531560169241276257001190784326027930132421776828348625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14071882787944762221037276143953120696304819015260938859970331105890211215827736571641653148707894817336151390918530523777008056640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanH0) - ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanP6) / (13 : Rat))) = N3.frac (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((31251863258679341391173103087933220694251020340152843952151203406552279466528389531560169241276257001190784326027930132421776828348625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14071882787944762221037276143953120696304819015260938859970331105890211215827736571641653148707894817336151390918530523777008056640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (491155397258282101441429331435200729473268229097321956578092964984162770542880317785972206966170102279655101648930315510165246262003186895661718403764943857125 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanH0) + ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanP6) / (13 : Rat))) = N3.frac (491155397258282101441429331435200729473268229097321956578092964984162770542880317785972206966170102279655101648930315510165246262003186895661718403764943857125) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8732748313 : Int) * 1099511627776 - (17465496625 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082P00AtanUp - q11EdgeS000G019082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((491155397258282101441429331435200729473268229097321956578092964984162770542880317785972206966170102279655101648930315510165246262003186895661718403764943857125 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanH0) + ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P00AtanUp - q11EdgeS000G019082P00AtanDown)) = N3.frac (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P00AtanSeries.lo = N3.frac (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4d322772451a5b5
  have hBridge52 : q11EdgeS000G019082P00AtanSeries.hi = N3.frac (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b7b90f627511bed
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanH0) - ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanP6) / (13 : Rat))) = q11EdgeS000G019082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanH0) + ((q11EdgeS000G019082P00AtanDown * q11EdgeS000G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P00AtanUp - q11EdgeS000G019082P00AtanDown)) = q11EdgeS000G019082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_57a46a5e067adbd4 : q11EdgeS000G019082P00AtanShifted.lo = N3.frac (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ade96821aa75ddff : q11EdgeS000G019082P00AtanShifted.hi = N3.frac (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanShifted_exact : atanS q11EdgeS000G019082P00AtanReduced = q11EdgeS000G019082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P00AtanReduced q11EdgeS000G019082P00AtanRatio q11EdgeS000G019082P00AtanIndex q11EdgeS000G019082P00AtanSeries q11EdgeS000G019082P00AtanShifted
    q11EdgeS000G019082P00AtanIndex_exact q11EdgeS000G019082P00AtanRatio_exact q11EdgeS000G019082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P00AtanSeries.lo = N3.frac (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4d322772451a5b5
  have hBridge5 : q11EdgeS000G019082P00AtanSeries.hi = N3.frac (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b7b90f627511bed
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P00AtanSeries.lo) = N3.frac (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P00AtanSeries.hi) = N3.frac (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P00AtanShifted.lo = N3.frac (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57a46a5e067adbd4
  have hBridge17 : q11EdgeS000G019082P00AtanShifted.hi = N3.frac (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ade96821aa75ddff
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P00AtanSeries.lo) = q11EdgeS000G019082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P00AtanSeries.hi) = q11EdgeS000G019082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_233ec60aa50b6186 : q11EdgeS000G019082P00AtanPositive.lo = N3.frac (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf6328e6c770d81f : q11EdgeS000G019082P00AtanPositive.hi = N3.frac (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P00AtanPositive_exact : atanP q11EdgeS000G019082P00AtanMagnitude = q11EdgeS000G019082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P00AtanMagnitude q11EdgeS000G019082P00AtanReduced q11EdgeS000G019082P00AtanShifted q11EdgeS000G019082P00AtanPositive
    q11EdgeS000G019082P00AtanReduced_exact q11EdgeS000G019082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P00AtanMagnitude = N3.frac (673847020435662328551) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (673847020435662328551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663143111023162328550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P00AtanShifted.lo = N3.frac (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57a46a5e067adbd4
  have hBridge24 : q11EdgeS000G019082P00AtanShifted.hi = N3.frac (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ade96821aa75ddff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (491155397286405934131226105447717538916474864345811077245361690082252915592145291780999475437833939962154100817109196332637998527668277708556426566089312052709 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P00AtanShifted.hi) = N3.frac (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (491155397258282101441409827805656638032829871432586437552807886505007618881620398907059443133424965036766806317666206367948418356175373812355763470598439950875 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P00AtanShifted.lo) = N3.frac (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P00AtanPositive.lo = N3.frac (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_233ec60aa50b6186
  have hBridge46 : q11EdgeS000G019082P00AtanPositive.hi = N3.frac (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf6328e6c770d81f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P00AtanShifted.hi) = q11EdgeS000G019082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P00AtanShifted.lo) = q11EdgeS000G019082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P00AtanValue_exact : atanI q11EdgeS000G019082P00AtanArgument = q11EdgeS000G019082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P00AtanArgument q11EdgeS000G019082P00AtanMagnitude q11EdgeS000G019082P00AtanPositive q11EdgeS000G019082P00AtanValue
    q11EdgeS000G019082P00AtanMagnitude_exact q11EdgeS000G019082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P00AtanArgument = N3.frac (673847020435662328551) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (673847020435662328551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673847020435662328551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P00AtanPositive.lo = N3.frac (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_233ec60aa50b6186
  have hBridge10 : q11EdgeS000G019082P00AtanPositive.hi = N3.frac (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf6328e6c770d81f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709644798330 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2486694653886141264183800145793188350182766961395634374213906106104814690836635791447735997543242381541489997294417215449276710900748282760611623124985329600112748749737951232 rfl
  have hInt13 : (4585434366916464054446739673463579041083335783029285103557788542925250958875714316214603777407920858286174123590272943145366956818784695209373670868530938652771824492083499307 : Int) * 1099511627776 < ((1709644798330 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 462302944767492946511082452078795726049205857884562694631591087412992246344335515046602028633164673635743816436101652522927115521439867841132047380283508799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P00AtanPositive.lo) = N3.frac (1709644798330) 1099511627776 := root129_rdn_cert (1709644798330 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709644798332 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2486694670100472117984945153514154049145742347764207554862552115982425542138136722023966189984821114513030540910787462826363101730804090318190881484296414905878453218101428223 rfl
  have hInt17 : (4585434366919146152153003090034466850664074313537377537337362427901134718640730080082310689320122041925635416239183522843850017306990369525907879459058901357630861753301249749 : Int) * 1099511627776 ≤ (1709644798332 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 462302928553162092709937444357830027086230471515989513982945077535381395042834584470371836191585940664203272819731405145840724691384060283552789020972423494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G019082P00AtanPositive.hi) = N3.frac (1709644798332) 1099511627776 := root129_rup_cert (1709644798332 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P00AtanValue.lo = N3.frac (854822399165) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G019082P00AtanValue.hi = N3.frac (427411199583) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709644798330 : Int) * 549755813888 = (854822399165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P00AtanPositive.lo) = q11EdgeS000G019082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709644798332 : Int) * 274877906944 = (427411199583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P00AtanPositive.hi) = q11EdgeS000G019082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P00 : EV := ⟨⟨((-245331431887 : Rat) / 549755813888), ((-490662863771 : Rat) / 1099511627776)⟩, ⟨((1689511966037 : Rat) / 2199023255552), ((1689511966039 : Rat) / 2199023255552)⟩, ⟨((854822399165 : Rat) / 549755813888), ((427411199583 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G019082P00AtU_exact : edge q11EdgeS000G019082P00U q11EdgeS000G019082Y = q11EdgeS000G019082P00 := by
  refine q11Edge082_exact q11EdgeS000G019082P00U q11EdgeS000G019082Y q11EdgeS000G019082P00LogArgument q11EdgeS000G019082P00AtanArgument q11EdgeS000G019082P00LogValue q11EdgeS000G019082P00AtanValue q11EdgeS000G019082P00
    q11EdgeS000G019082P00LogArgument_exact q11EdgeS000G019082P00AtanArgument_exact q11EdgeS000G019082P00LogValue_exact q11EdgeS000G019082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P00U = N3.frac (673847020435662328551) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (673847020435662328551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673847020435662328551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P00LogValue.lo = N3.frac (1689511966037) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082P00LogValue.hi = N3.frac (1689511966039) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689511966037 : Int) * (2199023255552 : Int) = (1689511966037 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.lo) = N3.frac (1689511966037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689511966039 : Int) * (2199023255552 : Int) = (1689511966039 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.hi) = N3.frac (1689511966039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P00AtanValue.lo = N3.frac (854822399165) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G019082P00AtanValue.hi = N3.frac (427411199583) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689511966037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509511289515 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509511289515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673847020435662328551 : Int) * (-509511289515 : Int) * (137469701954088332288063438848000 : Int) = (-68666532863602974022625522288553 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.lo) - (1 : Rat))) = N3.frac (-68666532863602974022625522288553) (137469701954088332288063438848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (854822399165 : Int) * (1073982046516315096000495616 : Int) = (57187134527737972753515625 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P00AtanValue.lo) = N3.frac (57187134527737972753515625) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-68666532863602974022625522288553 : Int) * 1073982046516315096000495616 + (57187134527737972753515625 : Int) * 137469701954088332288063438848000) * (137469701954088332288063438848000 : Int) = (-61346579644052513510175522288553 : Int) * 137469701954088332288063438848000 * 1073982046516315096000495616 := rfl
  have hBridge57 : ((q11EdgeS000G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P00AtanValue.lo)) = N3.frac (-61346579644052513510175522288553) (137469701954088332288063438848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689511966039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509511289513 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509511289513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673847020435662328551 : Int) * (-509511289513 : Int) * (687348509770441661440317194240000 : Int) = (-343332664316667176072256286785663 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.hi) - (1 : Rat))) = N3.frac (-343332664316667176072256286785663) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (427411199583 : Int) * (536991023258157548000247808 : Int) = (28593567263902436093671875 : Int) * 62513982790773449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P00AtanValue.hi) = N3.frac (28593567263902436093671875) (536991023258157548000247808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-343332664316667176072256286785663 : Int) * 536991023258157548000247808 + (28593567263902436093671875 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (-306732898218872057872356286785663 : Int) * 687348509770441661440317194240000 * 536991023258157548000247808 := rfl
  have hBridge77 : ((q11EdgeS000G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P00AtanValue.hi)) = N3.frac (-306732898218872057872356286785663) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137469701954088332288063438848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-490662863774 : Int) * 137469701954088332288063438848000 ≤ (-61346579644052513510175522288553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29019181023596770788325690703872 rfl
  have hInt80 : (-61346579644052513510175522288553 : Int) * 1099511627776 < ((-490662863774 : Int)+1) * 137469701954088332288063438848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108450520930491561499737748144127 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P00AtanValue.lo))) = N3.frac (-490662863774) 1099511627776 := root129_rdn_cert (-490662863774 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-490662863771 : Int)-1) * 687348509770441661440317194240000 < (-306732898218872057872356286785663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299280445646364669518979123904511 rfl
  have hInt84 : (-306732898218872057872356286785663 : Int) * 1099511627776 ≤ (-490662863771 : Int) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388068064124076991921338070335488 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P00AtanValue.hi))) = N3.frac (-490662863771) 1099511627776 := root129_rup_cert (-490662863771 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P00.g.lo = N3.frac (-245331431887) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-490662863774 : Int) * 549755813888 = (-245331431887 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P00AtanValue.lo))) = q11EdgeS000G019082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P00.g.hi = N3.frac (-490662863771) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-490662863771 : Int) * 1099511627776 = (-490662863771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P00AtanValue.hi))) = q11EdgeS000G019082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P00.l.lo = N3.frac (1689511966037) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689511966037 : Int) * 2199023255552 = (1689511966037 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.lo) = q11EdgeS000G019082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P00.l.hi = N3.frac (1689511966039) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689511966039 : Int) * 2199023255552 = (1689511966039 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P00LogValue.hi) = q11EdgeS000G019082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P00.a.lo = N3.frac (854822399165) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854822399165 : Int) * 549755813888 = (854822399165 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G019082P00AtanValue.lo = q11EdgeS000G019082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P00.a.hi = N3.frac (427411199583) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427411199583 : Int) * 274877906944 = (427411199583 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G019082P00AtanValue.hi = q11EdgeS000G019082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P00_exact : edge (q11EdgeS000G019082X - pinnedEdge 0) q11EdgeS000G019082Y = q11EdgeS000G019082P00 := by
  rw [q11EdgeS000G019082P00U_exact]
  exact q11EdgeS000G019082P00AtU_exact

end Li2Lean.P0.Q11Data
end
