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
def q11EdgeS000G019082F01U : Rat := ((1220844369854930007301 : Rat) / 312569913953867245000)
def q11EdgeS000G019082F01LogArgument : Rat := ((1490575549083192138431171043521687913304601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082F01AtanArgument : Rat := ((1220844369854930007301 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082F01U_exact : q11EdgeS000G019082X + frequencyEdge 1 = q11EdgeS000G019082F01U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 2 + (3 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (1220844369854930007301 : Int) * 312569913953867245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G019082X + frequencyEdge 1) = N3.frac (1220844369854930007301) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082F01U = N3.frac (1220844369854930007301) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1220844369854930007301 : Int) * 312569913953867245000 = (1220844369854930007301 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X + frequencyEdge 1) = q11EdgeS000G019082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082F01LogArgument_exact : q11EdgeS000G019082F01U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082F01LogArgument := by
  have hBridge1 : q11EdgeS000G019082F01U = N3.frac (1220844369854930007301) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1220844369854930007301 : Int) * (1220844369854930007301 : Int) * (97699951109127973476262091083890025000000 : Int) = (1490460975406481132336014793521687913304601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082F01U * q11EdgeS000G019082F01U) = N3.frac (1490460975406481132336014793521687913304601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01U ^ 2) = (q11EdgeS000G019082F01U * q11EdgeS000G019082F01U) := pow_two q11EdgeS000G019082F01U
  have hBridge8 : (q11EdgeS000G019082F01U ^ 2) = N3.frac (1490460975406481132336014793521687913304601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1490460975406481132336014793521687913304601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (1490575549083192138431171043521687913304601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082F01U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (1490575549083192138431171043521687913304601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082F01LogArgument = N3.frac (1490575549083192138431171043521687913304601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1490575549083192138431171043521687913304601 : Int) * 97699951109127973476262091083890025000000 = (1490575549083192138431171043521687913304601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082F01U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082F01AtanArgument_exact : q11EdgeS000G019082F01U / q11EdgeS000G019082Y = q11EdgeS000G019082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G019082F01U = N3.frac (1220844369854930007301) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1220844369854930007301 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (1220844369854930007301 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082F01U / q11EdgeS000G019082Y) = N3.frac (1220844369854930007301) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082F01AtanArgument = N3.frac (1220844369854930007301) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1220844369854930007301 : Int) * 10703909412500000000 = (1220844369854930007301 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082F01U / q11EdgeS000G019082Y) = q11EdgeS000G019082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082F01LogK : Int := 4
def q11EdgeS000G019082F01LogDown : Rat := ((524215061551 : Rat) / 549755813888)
def q11EdgeS000G019082F01LogUp : Rat := ((1048430123103 : Rat) / 1099511627776)
def q11EdgeS000G019082F01LogY : Rat := ((-25540752337 : Rat) / 1073970875439)
theorem q11EdgeS000G019082F01LogK_exact : logRed q11EdgeS000G019082F01LogArgument = q11EdgeS000G019082F01LogK := by
  have hBridge1 : q11EdgeS000G019082F01LogArgument = N3.frac (1490575549083192138431171043521687913304601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17614403726870650968265433953740656855401 : Int) * 1490575549083192138431171043521687913304601 + (-268737079280894559224337634803652268430277 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082F01LogArgument.num = (1490575549083192138431171043521687913304601 : Int) ∧ q11EdgeS000G019082F01LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (17614403726870650968265433953740656855401) (-268737079280894559224337634803652268430277) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1490575549083192138431171043521687913304601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1490575549083192138431171043521687913304601 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1490575549083192138431171043521687913304601 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563199217746047575620193457342240400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1490575549083192138431171043521687913304601 : Int) * 1 * (1563199217746047575620193457342240400000000 : Int) = (1490575549083192138431171043521687913304601 : Int) * 97699951109127973476262091083890025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082F01LogArgument / pow2z (4 : Int)) = N3.frac (1490575549083192138431171043521687913304601) (1563199217746047575620193457342240400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1563199217746047575620193457342240400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563199217746047575620193457342240399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1490575549083192138431171043521687913304601 : Int) * 3 ≤ (4 : Int) * 1563199217746047575620193457342240400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1781070223734613887187260698803897860086197 rfl
  have hBridge42 : (q11EdgeS000G019082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1563199217746047575620193457342240400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563199217746047575620193457342240399999999 rfl
  have hInt45 : (2 : Int) * 1563199217746047575620193457342240400000000 ≤ (1490575549083192138431171043521687913304601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345328211757481264053126215880582939913803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G019082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1490575549083192138431171043521687913304601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G019082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G019082F01LogDown_exact : rdn (q11EdgeS000G019082F01LogArgument / pow2z q11EdgeS000G019082F01LogK) = q11EdgeS000G019082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogArgument = N3.frac (1490575549083192138431171043521687913304601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563199217746047575620193457342240400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1490575549083192138431171043521687913304601 : Int) * 1 * (1563199217746047575620193457342240400000000 : Int) = (1490575549083192138431171043521687913304601 : Int) * 97699951109127973476262091083890025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F01LogArgument / pow2z q11EdgeS000G019082F01LogK) = N3.frac (1490575549083192138431171043521687913304601) (1563199217746047575620193457342240400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563199217746047575620193457342240400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048430123102 : Int) * 1563199217746047575620193457342240400000000 ≤ (1490575549083192138431171043521687913304601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1126809887195120522027528800128892020197376 rfl
  have hInt18 : (1490575549083192138431171043521687913304601 : Int) * 1099511627776 < ((1048430123102 : Int)+1) * 1563199217746047575620193457342240400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436389330550927053592664657213348379802623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082F01LogArgument / pow2z q11EdgeS000G019082F01LogK)) = N3.frac (1048430123102) 1099511627776 := root129_rdn_cert (1048430123102 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F01LogDown = N3.frac (524215061551) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048430123102 : Int) * 549755813888 = (524215061551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082F01LogArgument / pow2z q11EdgeS000G019082F01LogK)) = q11EdgeS000G019082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F01LogUp_exact : rup (q11EdgeS000G019082F01LogArgument / pow2z q11EdgeS000G019082F01LogK) = q11EdgeS000G019082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogArgument = N3.frac (1490575549083192138431171043521687913304601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563199217746047575620193457342240400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1490575549083192138431171043521687913304601 : Int) * 1 * (1563199217746047575620193457342240400000000 : Int) = (1490575549083192138431171043521687913304601 : Int) * 97699951109127973476262091083890025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F01LogArgument / pow2z q11EdgeS000G019082F01LogK) = N3.frac (1490575549083192138431171043521687913304601) (1563199217746047575620193457342240400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563199217746047575620193457342240400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048430123103 : Int)-1) * 1563199217746047575620193457342240400000000 < (1490575549083192138431171043521687913304601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126809887195120522027528800128892020197375 rfl
  have hInt18 : (1490575549083192138431171043521687913304601 : Int) * 1099511627776 ≤ (1048430123103 : Int) * 1563199217746047575620193457342240400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436389330550927053592664657213348379802624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082F01LogArgument / pow2z q11EdgeS000G019082F01LogK)) = N3.frac (1048430123103) 1099511627776 := root129_rup_cert (1048430123103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F01LogUp = N3.frac (1048430123103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048430123103 : Int) * 1099511627776 = (1048430123103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082F01LogArgument / pow2z q11EdgeS000G019082F01LogK)) = q11EdgeS000G019082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F01LogY_exact : logCoordinate q11EdgeS000G019082F01LogDown = q11EdgeS000G019082F01LogY := by
  have hBridge1 : q11EdgeS000G019082F01LogDown = N3.frac (524215061551) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524215061551 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25540752337 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082F01LogDown - (1 : Rat)) = N3.frac (-25540752337) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524215061551 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073970875439 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082F01LogDown + (1 : Rat)) = N3.frac (1073970875439) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25540752337 : Int) * 549755813888 * (1073970875439 : Int) = (-25540752337 : Int) * 549755813888 * (1073970875439 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082F01LogDown - (1 : Rat)) / (q11EdgeS000G019082F01LogDown + (1 : Rat))) = N3.frac (-25540752337) (1073970875439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082F01LogDown = ((q11EdgeS000G019082F01LogDown - (1 : Rat)) / (q11EdgeS000G019082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082F01LogDown = N3.frac (-25540752337) (1073970875439) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt23 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25540752337 : Int) * 1073970875439 = (-25540752337 : Int) * 1073970875439 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082F01LogDown = q11EdgeS000G019082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082F01LogH0 : Rat := ((112297380081107608087424023463035097522327309731722752355555403062821636545457485807387104747487530782581744870630055533076 : Rat) / 112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055)
def q11EdgeS000G019082F01LogH1 : Rat := ((32458532059324006694170354076331499950333382675201375600261722824112336207244748432117321772166109 : Rat) / 97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455)
def q11EdgeS000G019082F01LogH2 : Rat := ((16885860434515500771994380443009242798433208837358097748154442378526248096 : Rat) / 84395193632797880184353296984126709453178875528815633073719110620423424855)
def q11EdgeS000G019082F01LogH3 : Rat := ((2091489780580080216697512192687770830975988628625 : Rat) / 14633988232063599017617833011058730110112706722251)
def q11EdgeS000G019082F01LogH4 : Rat := ((1410379869385865814058228 : Rat) / 12687547854203332587869931)
def q11EdgeS000G019082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F01LogP1 : Rat := ((652330029939970961569 : Rat) / 1153413441291212053442721)
def q11EdgeS000G019082F01LogP2 : Rat := ((425534467961483411122472719594950474941761 : Rat) / 1330362566551236274328893910096248191828427883841)
def q11EdgeS000G019082F01LogP3 : Rat := ((277588912225804087491049936933515743434958832569009326444183009 : Rat) / 1534458066050870548806423581529576535512343191433011510431256556734971361)
def q11EdgeS000G019082F01LogP4 : Rat := ((181079583423262751687136950773461309887676855443906151280425740269744983576341781121 : Rat) / 1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281)
def q11EdgeS000G019082F01LogP5 : Rat := ((118123650076014460233568087451722585376527275595890008733193187642964976608010395443241679028696500738849 : Rat) / 2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601)
def q11EdgeS000G019082F01LogP6 : Rat := ((77055604190705165994574209389752237712452975050566962841558764331037192993285780612212435727530097158233801340782413484294081 : Rat) / 2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321)
theorem q11EdgeS000G019082F01LogH6_exact : hsum (q11EdgeS000G019082F01LogY ^ 2) 6 0 = q11EdgeS000G019082F01LogH6 := by
  have hBridge1 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt2 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge6 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge8 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082F01LogH5_exact : hsum (q11EdgeS000G019082F01LogY ^ 2) 5 1 = q11EdgeS000G019082F01LogH5 := by
  have hBridge1 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt2 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge6 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge8 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652330029939970961569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153413441291212053442721 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH6)) = q11EdgeS000G019082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 5 0 q11EdgeS000G019082F01LogH6 q11EdgeS000G019082F01LogH5 q11EdgeS000G019082F01LogH6_exact hBridge32
theorem q11EdgeS000G019082F01LogH4_exact : hsum (q11EdgeS000G019082F01LogY ^ 2) 4 2 = q11EdgeS000G019082F01LogH4 := by
  have hBridge1 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt2 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge6 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge8 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogH4 = N3.frac (1410379869385865814058228) (12687547854203332587869931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12687547854203332587869931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652330029939970961569 : Int) * (1 : Int) * (12687547854203332587869931 : Int) = (652330029939970961569 : Int) * 1153413441291212053442721 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH5) = N3.frac (652330029939970961569) (12687547854203332587869931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12687547854203332587869931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12687547854203332587869931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12687547854203332587869931 + (652330029939970961569 : Int) * 9) * (12687547854203332587869931 : Int) = (1410379869385865814058228 : Int) * 9 * 12687547854203332587869931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH5)) = N3.frac (1410379869385865814058228) (12687547854203332587869931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12687547854203332587869931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12687547854203332587869931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1410379869385865814058228 : Int) * 12687547854203332587869931 = (1410379869385865814058228 : Int) * 12687547854203332587869931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH5)) = q11EdgeS000G019082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 4 1 q11EdgeS000G019082F01LogH5 q11EdgeS000G019082F01LogH4 q11EdgeS000G019082F01LogH5_exact hBridge32
theorem q11EdgeS000G019082F01LogH3_exact : hsum (q11EdgeS000G019082F01LogY ^ 2) 3 3 = q11EdgeS000G019082F01LogH3 := by
  have hBridge1 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt2 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge6 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge8 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogH3 = N3.frac (2091489780580080216697512192687770830975988628625) (14633988232063599017617833011058730110112706722251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F01LogH4 = N3.frac (1410379869385865814058228) (12687547854203332587869931) := rfl
  have hInt19 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12687547854203332587869931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14633988232063599017617833011058730110112706722251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652330029939970961569 : Int) * (1410379869385865814058228 : Int) * (14633988232063599017617833011058730110112706722251 : Int) = (920033142423214180678905393666529531316239732 : Int) * 1153413441291212053442721 * 12687547854203332587869931 := rfl
  have hBridge23 : ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH4) = N3.frac (920033142423214180678905393666529531316239732) (14633988232063599017617833011058730110112706722251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14633988232063599017617833011058730110112706722251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14633988232063599017617833011058730110112706722251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14633988232063599017617833011058730110112706722251 + (920033142423214180678905393666529531316239732 : Int) * 7) * (14633988232063599017617833011058730110112706722251 : Int) = (2091489780580080216697512192687770830975988628625 : Int) * 7 * 14633988232063599017617833011058730110112706722251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH4)) = N3.frac (2091489780580080216697512192687770830975988628625) (14633988232063599017617833011058730110112706722251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14633988232063599017617833011058730110112706722251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14633988232063599017617833011058730110112706722251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2091489780580080216697512192687770830975988628625 : Int) * 14633988232063599017617833011058730110112706722251 = (2091489780580080216697512192687770830975988628625 : Int) * 14633988232063599017617833011058730110112706722251 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH4)) = q11EdgeS000G019082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 3 2 q11EdgeS000G019082F01LogH4 q11EdgeS000G019082F01LogH3 q11EdgeS000G019082F01LogH4_exact hBridge32
theorem q11EdgeS000G019082F01LogH2_exact : hsum (q11EdgeS000G019082F01LogY ^ 2) 2 4 = q11EdgeS000G019082F01LogH2 := by
  have hBridge1 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt2 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge6 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge8 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogH2 = N3.frac (16885860434515500771994380443009242798433208837358097748154442378526248096) (84395193632797880184353296984126709453178875528815633073719110620423424855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F01LogH3 = N3.frac (2091489780580080216697512192687770830975988628625) (14633988232063599017617833011058730110112706722251) := rfl
  have hInt19 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14633988232063599017617833011058730110112706722251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16879038726559576036870659396825341890635775105763126614743822124084684971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652330029939970961569 : Int) * (2091489780580080216697512192687770830975988628625 : Int) * (16879038726559576036870659396825341890635775105763126614743822124084684971 : Int) = (1364341591184947024744209236780181559486746318994226682124050888312625 : Int) * 1153413441291212053442721 * 14633988232063599017617833011058730110112706722251 := rfl
  have hBridge23 : ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH3) = N3.frac (1364341591184947024744209236780181559486746318994226682124050888312625) (16879038726559576036870659396825341890635775105763126614743822124084684971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16879038726559576036870659396825341890635775105763126614743822124084684971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84395193632797880184353296984126709453178875528815633073719110620423424855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16879038726559576036870659396825341890635775105763126614743822124084684971 + (1364341591184947024744209236780181559486746318994226682124050888312625 : Int) * 5) * (84395193632797880184353296984126709453178875528815633073719110620423424855 : Int) = (16885860434515500771994380443009242798433208837358097748154442378526248096 : Int) * 5 * 16879038726559576036870659396825341890635775105763126614743822124084684971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH3)) = N3.frac (16885860434515500771994380443009242798433208837358097748154442378526248096) (84395193632797880184353296984126709453178875528815633073719110620423424855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84395193632797880184353296984126709453178875528815633073719110620423424855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84395193632797880184353296984126709453178875528815633073719110620423424855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16885860434515500771994380443009242798433208837358097748154442378526248096 : Int) * 84395193632797880184353296984126709453178875528815633073719110620423424855 = (16885860434515500771994380443009242798433208837358097748154442378526248096 : Int) * 84395193632797880184353296984126709453178875528815633073719110620423424855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH3)) = q11EdgeS000G019082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 2 3 q11EdgeS000G019082F01LogH3 q11EdgeS000G019082F01LogH2 q11EdgeS000G019082F01LogH3_exact hBridge32
theorem q11EdgeS000G019082F01LogH1_exact : hsum (q11EdgeS000G019082F01LogY ^ 2) 1 5 = q11EdgeS000G019082F01LogH1 := by
  have hBridge1 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt2 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge6 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge8 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogH1 = N3.frac (32458532059324006694170354076331499950333382675201375600261722824112336207244748432117321772166109) (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F01LogH2 = N3.frac (16885860434515500771994380443009242798433208837358097748154442378526248096) (84395193632797880184353296984126709453178875528815633073719110620423424855) := rfl
  have hInt19 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84395193632797880184353296984126709453178875528815633073719110620423424855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652330029939970961569 : Int) * (16885860434515500771994380443009242798433208837358097748154442378526248096 : Int) * (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 : Int) = (11015153842809667689096083999512371812849782432634715944912101763184281195387195683902975422624 : Int) * 1153413441291212053442721 * 84395193632797880184353296984126709453178875528815633073719110620423424855 := rfl
  have hBridge23 : ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH2) = N3.frac (11015153842809667689096083999512371812849782432634715944912101763184281195387195683902975422624) (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 + (11015153842809667689096083999512371812849782432634715944912101763184281195387195683902975422624 : Int) * 3) * (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 : Int) = (32458532059324006694170354076331499950333382675201375600261722824112336207244748432117321772166109 : Int) * 3 * 97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH2)) = N3.frac (32458532059324006694170354076331499950333382675201375600261722824112336207244748432117321772166109) (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32458532059324006694170354076331499950333382675201375600261722824112336207244748432117321772166109 : Int) * 97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 = (32458532059324006694170354076331499950333382675201375600261722824112336207244748432117321772166109 : Int) * 97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH2)) = q11EdgeS000G019082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 1 4 q11EdgeS000G019082F01LogH2 q11EdgeS000G019082F01LogH1 q11EdgeS000G019082F01LogH2_exact hBridge32
theorem q11EdgeS000G019082F01LogH0_exact : hsum (q11EdgeS000G019082F01LogY ^ 2) 0 6 = q11EdgeS000G019082F01LogH0 := by
  have hBridge1 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt2 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge6 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge8 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F01LogH0 = N3.frac (112297380081107608087424023463035097522327309731722752355555403062821636545457485807387104747487530782581744870630055533076) (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F01LogH1 = N3.frac (32458532059324006694170354076331499950333382675201375600261722824112336207244748432117321772166109) (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455) := rfl
  have hInt19 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652330029939970961569 : Int) * (32458532059324006694170354076331499950333382675201375600261722824112336207244748432117321772166109 : Int) * (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 : Int) = (21173675190066336598125341529998696204036992912501156381488104691132708348375143678419657690902273345591117616723265021 : Int) * 1153413441291212053442721 * 97342550716443591079443773976995962735561598678306222652950432167047455778148083709300256390230455 := rfl
  have hBridge23 : ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH1) = N3.frac (21173675190066336598125341529998696204036992912501156381488104691132708348375143678419657690902273345591117616723265021) (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 + (21173675190066336598125341529998696204036992912501156381488104691132708348375143678419657690902273345591117616723265021 : Int) * 1) * (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 : Int) = (112297380081107608087424023463035097522327309731722752355555403062821636545457485807387104747487530782581744870630055533076 : Int) * 1 * 112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH1)) = N3.frac (112297380081107608087424023463035097522327309731722752355555403062821636545457485807387104747487530782581744870630055533076) (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112297380081107608087424023463035097522327309731722752355555403062821636545457485807387104747487530782581744870630055533076 : Int) * 112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 = (112297380081107608087424023463035097522327309731722752355555403062821636545457485807387104747487530782581744870630055533076 : Int) * 112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F01LogY ^ 2) * q11EdgeS000G019082F01LogH1)) = q11EdgeS000G019082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 0 5 q11EdgeS000G019082F01LogH1 q11EdgeS000G019082F01LogH0 q11EdgeS000G019082F01LogH1_exact hBridge32
theorem q11EdgeS000G019082F01LogP0_exact : (q11EdgeS000G019082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F01LogP0 := by
  have hBridge1 : q11EdgeS000G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082F01LogP1_exact : (q11EdgeS000G019082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F01LogP1 := by
  have hBridge1 : q11EdgeS000G019082F01LogP1 = N3.frac (652330029939970961569) (1153413441291212053442721) := rfl
  have hBridge2 : q11EdgeS000G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt4 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge8 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge10 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (652330029939970961569 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1 * 1153413441291212053442721 := rfl
  have hBridge15 : (q11EdgeS000G019082F01LogP0 * (q11EdgeS000G019082F01LogY ^ 2)) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (652330029939970961569 : Int) * 1153413441291212053442721 = (652330029939970961569 : Int) * 1153413441291212053442721 := rfl
  have hBridge19 : (q11EdgeS000G019082F01LogP0 * (q11EdgeS000G019082F01LogY ^ 2)) = q11EdgeS000G019082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 0 q11EdgeS000G019082F01LogP0 q11EdgeS000G019082F01LogP1 q11EdgeS000G019082F01LogP0_exact hBridge19
theorem q11EdgeS000G019082F01LogP2_exact : (q11EdgeS000G019082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F01LogP2 := by
  have hBridge1 : q11EdgeS000G019082F01LogP2 = N3.frac (425534467961483411122472719594950474941761) (1330362566551236274328893910096248191828427883841) := rfl
  have hBridge2 : q11EdgeS000G019082F01LogP1 = N3.frac (652330029939970961569) (1153413441291212053442721) := rfl
  have hBridge3 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt4 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge8 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge10 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge9.trans hBridge8
  have hInt11 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330362566551236274328893910096248191828427883841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (652330029939970961569 : Int) * (652330029939970961569 : Int) * (1330362566551236274328893910096248191828427883841 : Int) = (425534467961483411122472719594950474941761 : Int) * 1153413441291212053442721 * 1153413441291212053442721 := rfl
  have hBridge15 : (q11EdgeS000G019082F01LogP1 * (q11EdgeS000G019082F01LogY ^ 2)) = N3.frac (425534467961483411122472719594950474941761) (1330362566551236274328893910096248191828427883841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330362566551236274328893910096248191828427883841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330362566551236274328893910096248191828427883841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (425534467961483411122472719594950474941761 : Int) * 1330362566551236274328893910096248191828427883841 = (425534467961483411122472719594950474941761 : Int) * 1330362566551236274328893910096248191828427883841 := rfl
  have hBridge19 : (q11EdgeS000G019082F01LogP1 * (q11EdgeS000G019082F01LogY ^ 2)) = q11EdgeS000G019082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 1 q11EdgeS000G019082F01LogP1 q11EdgeS000G019082F01LogP2 q11EdgeS000G019082F01LogP1_exact hBridge19
theorem q11EdgeS000G019082F01LogP3_exact : (q11EdgeS000G019082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F01LogP3 := by
  have hBridge1 : q11EdgeS000G019082F01LogP3 = N3.frac (277588912225804087491049936933515743434958832569009326444183009) (1534458066050870548806423581529576535512343191433011510431256556734971361) := rfl
  have hBridge2 : q11EdgeS000G019082F01LogP2 = N3.frac (425534467961483411122472719594950474941761) (1330362566551236274328893910096248191828427883841) := rfl
  have hBridge3 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt4 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge8 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge10 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge9.trans hBridge8
  have hInt11 : (1330362566551236274328893910096248191828427883841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534458066050870548806423581529576535512343191433011510431256556734971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (425534467961483411122472719594950474941761 : Int) * (652330029939970961569 : Int) * (1534458066050870548806423581529576535512343191433011510431256556734971361 : Int) = (277588912225804087491049936933515743434958832569009326444183009 : Int) * 1330362566551236274328893910096248191828427883841 * 1153413441291212053442721 := rfl
  have hBridge15 : (q11EdgeS000G019082F01LogP2 * (q11EdgeS000G019082F01LogY ^ 2)) = N3.frac (277588912225804087491049936933515743434958832569009326444183009) (1534458066050870548806423581529576535512343191433011510431256556734971361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534458066050870548806423581529576535512343191433011510431256556734971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534458066050870548806423581529576535512343191433011510431256556734971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277588912225804087491049936933515743434958832569009326444183009 : Int) * 1534458066050870548806423581529576535512343191433011510431256556734971361 = (277588912225804087491049936933515743434958832569009326444183009 : Int) * 1534458066050870548806423581529576535512343191433011510431256556734971361 := rfl
  have hBridge19 : (q11EdgeS000G019082F01LogP2 * (q11EdgeS000G019082F01LogY ^ 2)) = q11EdgeS000G019082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 2 q11EdgeS000G019082F01LogP2 q11EdgeS000G019082F01LogP3 q11EdgeS000G019082F01LogP2_exact hBridge19
theorem q11EdgeS000G019082F01LogP4_exact : (q11EdgeS000G019082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F01LogP4 := by
  have hBridge1 : q11EdgeS000G019082F01LogP4 = N3.frac (181079583423262751687136950773461309887676855443906151280425740269744983576341781121) (1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281) := rfl
  have hBridge2 : q11EdgeS000G019082F01LogP3 = N3.frac (277588912225804087491049936933515743434958832569009326444183009) (1534458066050870548806423581529576535512343191433011510431256556734971361) := rfl
  have hBridge3 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt4 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge8 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge10 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge9.trans hBridge8
  have hInt11 : (1534458066050870548806423581529576535512343191433011510431256556734971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (277588912225804087491049936933515743434958832569009326444183009 : Int) * (652330029939970961569 : Int) * (1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281 : Int) = (181079583423262751687136950773461309887676855443906151280425740269744983576341781121 : Int) * 1534458066050870548806423581529576535512343191433011510431256556734971361 * 1153413441291212053442721 := rfl
  have hBridge15 : (q11EdgeS000G019082F01LogP3 * (q11EdgeS000G019082F01LogY ^ 2)) = N3.frac (181079583423262751687136950773461309887676855443906151280425740269744983576341781121) (1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181079583423262751687136950773461309887676855443906151280425740269744983576341781121 : Int) * 1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281 = (181079583423262751687136950773461309887676855443906151280425740269744983576341781121 : Int) * 1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281 := rfl
  have hBridge19 : (q11EdgeS000G019082F01LogP3 * (q11EdgeS000G019082F01LogY ^ 2)) = q11EdgeS000G019082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 3 q11EdgeS000G019082F01LogP3 q11EdgeS000G019082F01LogP4 q11EdgeS000G019082F01LogP3_exact hBridge19
theorem q11EdgeS000G019082F01LogP5_exact : (q11EdgeS000G019082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F01LogP5 := by
  have hBridge1 : q11EdgeS000G019082F01LogP5 = N3.frac (118123650076014460233568087451722585376527275595890008733193187642964976608010395443241679028696500738849) (2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601) := rfl
  have hBridge2 : q11EdgeS000G019082F01LogP4 = N3.frac (181079583423262751687136950773461309887676855443906151280425740269744983576341781121) (1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281) := rfl
  have hBridge3 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt4 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge8 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge10 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge9.trans hBridge8
  have hInt11 : (1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181079583423262751687136950773461309887676855443906151280425740269744983576341781121 : Int) * (652330029939970961569 : Int) * (2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601 : Int) = (118123650076014460233568087451722585376527275595890008733193187642964976608010395443241679028696500738849 : Int) * 1769864558480792565080795890490835686101119975969204048235462403037226468693601521987277388913281 * 1153413441291212053442721 := rfl
  have hBridge15 : (q11EdgeS000G019082F01LogP4 * (q11EdgeS000G019082F01LogY ^ 2)) = N3.frac (118123650076014460233568087451722585376527275595890008733193187642964976608010395443241679028696500738849) (2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118123650076014460233568087451722585376527275595890008733193187642964976608010395443241679028696500738849 : Int) * 2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601 = (118123650076014460233568087451722585376527275595890008733193187642964976608010395443241679028696500738849 : Int) * 2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601 := rfl
  have hBridge19 : (q11EdgeS000G019082F01LogP4 * (q11EdgeS000G019082F01LogY ^ 2)) = q11EdgeS000G019082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 4 q11EdgeS000G019082F01LogP4 q11EdgeS000G019082F01LogP5 q11EdgeS000G019082F01LogP4_exact hBridge19
theorem q11EdgeS000G019082F01LogP6_exact : (q11EdgeS000G019082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F01LogP6 := by
  have hBridge1 : q11EdgeS000G019082F01LogP6 = N3.frac (77055604190705165994574209389752237712452975050566962841558764331037192993285780612212435727530097158233801340782413484294081) (2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321) := rfl
  have hBridge2 : q11EdgeS000G019082F01LogP5 = N3.frac (118123650076014460233568087451722585376527275595890008733193187642964976608010395443241679028696500738849) (2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601) := rfl
  have hBridge3 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hInt4 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge8 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge10 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge9.trans hBridge8
  have hInt11 : (2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118123650076014460233568087451722585376527275595890008733193187642964976608010395443241679028696500738849 : Int) * (652330029939970961569 : Int) * (2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321 : Int) = (77055604190705165994574209389752237712452975050566962841558764331037192993285780612212435727530097158233801340782413484294081 : Int) * 2041385571016682577287743602209183615020423140705640930894071181056918251583802012067430637996302336531566431872969677601 * 1153413441291212053442721 := rfl
  have hBridge15 : (q11EdgeS000G019082F01LogP5 * (q11EdgeS000G019082F01LogY ^ 2)) = N3.frac (77055604190705165994574209389752237712452975050566962841558764331037192993285780612212435727530097158233801340782413484294081) (2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77055604190705165994574209389752237712452975050566962841558764331037192993285780612212435727530097158233801340782413484294081 : Int) * 2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321 = (77055604190705165994574209389752237712452975050566962841558764331037192993285780612212435727530097158233801340782413484294081 : Int) * 2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321 := rfl
  have hBridge19 : (q11EdgeS000G019082F01LogP5 * (q11EdgeS000G019082F01LogY ^ 2)) = q11EdgeS000G019082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01LogY ^ 2) 5 q11EdgeS000G019082F01LogP5 q11EdgeS000G019082F01LogP6 q11EdgeS000G019082F01LogP5_exact hBridge19
def q11EdgeS000G019082F01LogPositive : QI := ⟨((2996187371915 : Rat) / 1099511627776), ((2996187371917 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F01LogPositive_exact : logPos q11EdgeS000G019082F01LogArgument q11EdgeS000G019082F01LogK = q11EdgeS000G019082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082F01LogArgument q11EdgeS000G019082F01LogK q11EdgeS000G019082F01LogDown q11EdgeS000G019082F01LogUp q11EdgeS000G019082F01LogY q11EdgeS000G019082F01LogH0 q11EdgeS000G019082F01LogP6 q11EdgeS000G019082F01LogPositive
    q11EdgeS000G019082F01LogDown_exact q11EdgeS000G019082F01LogUp_exact q11EdgeS000G019082F01LogY_exact q11EdgeS000G019082F01LogH0_exact q11EdgeS000G019082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F01LogDown = N3.frac (524215061551) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G019082F01LogUp = N3.frac (1048430123103) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082F01LogY = N3.frac (-25540752337) (1073970875439) := rfl
  have hBridge7 : q11EdgeS000G019082F01LogH0 = N3.frac (112297380081107608087424023463035097522327309731722752355555403062821636545457485807387104747487530782581744870630055533076) (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055) := rfl
  have hBridge8 : q11EdgeS000G019082F01LogP6 = N3.frac (77055604190705165994574209389752237712452975050566962841558764331037192993285780612212435727530097158233801340782413484294081) (2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524215061551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524215061550 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073970875439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073970875438 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25540752337 : Int) * 1 < (0 : Int) * 1073970875439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25540752336 rfl
  have hBridge16 : q11EdgeS000G019082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082F01LogY) = N3.frac (25540752337) (1073970875439) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25540752337) (1073970875439))
  have hInt18 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25540752337 : Int) * (112297380081107608087424023463035097522327309731722752355555403062821636545457485807387104747487530782581744870630055533076 : Int) * (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 : Int) = (-2868159572745526390807355227573456500156404145709420730261223915709738671412557887369166527443055946713584139198082353518850627798612 : Int) * 1073970875439 * 112276206405917541750825898121505098826123272738810251199173914958130503837109110663708685089796628509236153753013332268055 := rfl
  have hBridge22 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0) = N3.frac (-2868159572745526390807355227573456500156404145709420730261223915709738671412557887369166527443055946713584139198082353518850627798612) (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2868159572745526390807355227573456500156404145709420730261223915709738671412557887369166527443055946713584139198082353518850627798612 : Int) * (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 : Int) = (-5736319145491052781614710455146913000312808291418841460522447831419477342825115774738333054886111893427168278396164707037701255597224 : Int) * 1 * 120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) = N3.frac (-5736319145491052781614710455146913000312808291418841460522447831419477342825115774738333054886111893427168278396164707037701255597224) (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2528730536075572937326477459371811237838895146000581116352455948048310451198663980306565916055069774825163466938005823571395611292461913731160549304845303919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25540752337 : Int) * (77055604190705165994574209389752237712452975050566962841558764331037192993285780612212435727530097158233801340782413484294081 : Int) * (2528730536075572937326477459371811237838895146000581116352455948048310451198663980306565916055069774825163466938005823571395611292461913731160549304845303919 : Int) = (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297 : Int) * 1073970875439 * 2354561556468577803878314487317201388637884371295031513172028164884629750145050739847008086939260084365722012621109357393633792347168333490192321 := rfl
  have hBridge32 : ((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) = N3.frac (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297) (2528730536075572937326477459371811237838895146000581116352455948048310451198663980306565916055069774825163466938005823571395611292461913731160549304845303919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073970875439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25540752337 : Int) * (-25540752337 : Int) * (1153413441291212053442721 : Int) = (652330029939970961569 : Int) * 1073970875439 * 1073970875439 := rfl
  have hBridge37 : (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) = N3.frac (652330029939970961569) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082F01LogY ^ 2) = (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogY) := pow_two q11EdgeS000G019082F01LogY
  have hBridge39 : (q11EdgeS000G019082F01LogY ^ 2) = N3.frac (652330029939970961569) (1153413441291212053442721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153413441291212053442721 - (652330029939970961569 : Int) * 1) * (1153413441291212053442721 : Int) = (1152761111261272082481152 : Int) * 1 * 1153413441291212053442721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2)) = N3.frac (1152761111261272082481152) (1153413441291212053442721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2528730536075572937326477459371811237838895146000581116352455948048310451198663980306565916055069774825163466938005823571395611292461913731160549304845303919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153413441291212053442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2527300375122652485616492503521360689948747069216801944305455703018962361901416391159391355882321163563555270165582459638278414006943760062288766111242518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152761111261272082481152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297 : Int) * 1153413441291212053442721 * (2527300375122652485616492503521360689948747069216801944305455703018962361901416391159391355882321163563555270165582459638278414006943760062288766111242518528 : Int) = (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297 : Int) * 2528730536075572937326477459371811237838895146000581116352455948048310451198663980306565916055069774825163466938005823571395611292461913731160549304845303919 * (1152761111261272082481152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))) = N3.frac (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297) (2527300375122652485616492503521360689948747069216801944305455703018962361901416391159391355882321163563555270165582459638278414006943760062288766111242518528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2527300375122652485616492503521360689948747069216801944305455703018962361901416391159391355882321163563555270165582459638278414006943760062288766111242518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297 : Int) * (1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264 : Int) = (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297 : Int) * 1 * 2527300375122652485616492503521360689948747069216801944305455703018962361901416391159391355882321163563555270165582459638278414006943760062288766111242518528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2)))) = N3.frac (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297) (1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G019082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G019082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G019082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048430123103 : Int) * 549755813888 - (524215061551 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G019082F01LogUp - q11EdgeS000G019082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048430123102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524215061551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048430123102 : Int) = (1 : Int) * 1099511627776 * (524215061551 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082F01LogUp - q11EdgeS000G019082F01LogDown) / q11EdgeS000G019082F01LogDown) = N3.frac (1) (1048430123102) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (69500760315872943354453543846837418973590544403462053468400031833021464952288950756883262286763831997997769929553517640052656385190953401712941068059169259520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5736319145491052781614710455146913000312808291418841460522447831419477342825115774738333054886111893427168278396164707037701255597224 : Int) * 1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264 - (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297 : Int) * 120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145) * (69500760315872943354453543846837418973590544403462053468400031833021464952288950756883262286763831997997769929553517640052656385190953401712941068059169259520 : Int) = (-3306302816352788347114625045821772922354873666191236802434837897127913680624907888837530708296972966678327500966741217848240067920225322543596091132022712359 : Int) * 120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 * 1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) = N3.frac (-3306302816352788347114625045821772922354873666191236802434837897127913680624907888837530708296972966678327500966741217848240067920225322543596091132022712359) (69500760315872943354453543846837418973590544403462053468400031833021464952288950756883262286763831997997769929553517640052656385190953401712941068059169259520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (69500760315872943354453543846837418973590544403462053468400031833021464952288950756883262286763831997997769929553517640052656385190953401712941068059169259520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6628109008395475707478861221965543649062208595606046053733828719427248473385710788429571369816191863822724335627891315465226782340140667125028712087552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3306302816352788347114625045821772922354873666191236802434837897127913680624907888837530708296972966678327500966741217848240067920225322543596091132022712359 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 69500760315872943354453543846837418973590544403462053468400031833021464952288950756883262286763831997997769929553517640052656385190953401712941068059169259520) * (6628109008395475707478861221965543649062208595606046053733828719427248473385710788429571369816191863822724335627891315465226782340140667125028712087552000000000000000000000 : Int) = (18061706678631464987735285957357127824288794302153594717210399214961446665827006401365346466121571684817000919128647123146254171579017293186707453613196201880151420702324361 : Int) * 69500760315872943354453543846837418973590544403462053468400031833021464952288950756883262286763831997997769929553517640052656385190953401712941068059169259520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) + ((q11EdgeS000G019082F01LogK : Rat) * L2.lo)) = N3.frac (18061706678631464987735285957357127824288794302153594717210399214961446665827006401365346466121571684817000919128647123146254171579017293186707453613196201880151420702324361) (6628109008395475707478861221965543649062208595606046053733828719427248473385710788429571369816191863822724335627891315465226782340140667125028712087552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5736319145491052781614710455146913000312808291418841460522447831419477342825115774738333054886111893427168278396164707037701255597224 : Int) * 1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264 + (1968058102812699962053894167791241809205312856525370849370534170810770428577183826480234058548376624231997020386982160607484362096017297 : Int) * 120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145) * (23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840 : Int) = (-1102100938784262782299379551504125308842981769244733401140751160970040962398049710016115320384494248588500584842139929727573465225885761625590937100486936563 : Int) * 120581375684733122104181322606826256578593822465831808671684309001196354236750220234465946852356451446535017543312933840161615763801145 * 1263650187561326242808246251760680344974373534608400972152727851509481180950708195579695677941160581781777635082791229819139207003471880031144383055621259264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) = N3.frac (-1102100938784262782299379551504125308842981769244733401140751160970040962398049710016115320384494248588500584842139929727573465225885761625590937100486936563) (23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048430123102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1102100938784262782299379551504125308842981769244733401140751160970040962398049710016115320384494248588500584842139929727573465225885761625590937100486936563 : Int) * 1048430123102 + (1 : Int) * 23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840) * (23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840 : Int) = (-1102100938762166011522947834557973480130433748408075680771327045954300661239799181319740995596106890988221327263580791898568011814160712833695727354466502643 : Int) * 23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840 * 1048430123102 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) + ((q11EdgeS000G019082F01LogUp - q11EdgeS000G019082F01LogDown) / q11EdgeS000G019082F01LogDown)) = N3.frac (-1102100938762166011522947834557973480130433748408075680771327045954300661239799181319740995596106890988221327263580791898568011814160712833695727354466502643) (23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2209369669465158569159620407321847883020736198535348684577942906475749491128570262809857123272063954607574778542630438488408927446713555708342904029184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1102100938762166011522947834557973480130433748408075680771327045954300661239799181319740995596106890988221327263580791898568011814160712833695727354466502643 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840) * (2209369669465158569159620407321847883020736198535348684577942906475749491128570262809857123272063954607574778542630438488408927446713555708342904029184000000000000000000000 : Int) = (6020568892879262308203981293475736646976339160223148243521097011857128108388306335302705413243508008528643039896820609669577066242610728798172285824092077378071731739547773 : Int) * 23166920105290981118151181282279139657863514801154017822800010611007154984096316918961087428921277332665923309851172546684218795063651133904313689353056419840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) + ((q11EdgeS000G019082F01LogUp - q11EdgeS000G019082F01LogDown) / q11EdgeS000G019082F01LogDown)) + ((q11EdgeS000G019082F01LogK : Rat) * L2.hi)) = N3.frac (6020568892879262308203981293475736646976339160223148243521097011857128108388306335302705413243508008528643039896820609669577066242610728798172285824092077378071731739547773) (2209369669465158569159620407321847883020736198535348684577942906475749491128570262809857123272063954607574778542630438488408927446713555708342904029184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6628109008395475707478861221965543649062208595606046053733828719427248473385710788429571369816191863822724335627891315465226782340140667125028712087552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996187371915 : Int) * 6628109008395475707478861221965543649062208595606046053733828719427248473385710788429571369816191863822724335627891315465226782340140667125028712087552000000000000000000000 ≤ (18061706678631464987735285957357127824288794302153594717210399214961446665827006401365346466121571684817000919128647123146254171579017293186707453613196201880151420702324361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4155553709061623708622440471955706262930767468583298925575249114031092287324049244036063600197512649180852066227422160697901193415531019637748337403920241771643309849051136 rfl
  have hInt115 : (18061706678631464987735285957357127824288794302153594717210399214961446665827006401365346466121571684817000919128647123146254171579017293186707453613196201880151420702324361 : Int) * 1099511627776 < ((2996187371915 : Int)+1) * 6628109008395475707478861221965543649062208595606046053733828719427248473385710788429571369816191863822724335627891315465226782340140667125028712087552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2472555299333851998856420750009837386131441127022747128158579605396156186061661544393507769618679214641872269400469154767325588924609647487280374683631758228356690150948863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) + ((q11EdgeS000G019082F01LogK : Rat) * L2.lo))) = N3.frac (2996187371915) 1099511627776 := root129_rdn_cert (2996187371915 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2209369669465158569159620407321847883020736198535348684577942906475749491128570262809857123272063954607574778542630438488408927446713555708342904029184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996187371917 : Int)-1) * 2209369669465158569159620407321847883020736198535348684577942906475749491128570262809857123272063954607574778542630438488408927446713555708342904029184000000000000000000000 < (6020568892879262308203981293475736646976339160223148243521097011857128108388306335302705413243508008528643039896820609669577066242610728798172285824092077378071731739547773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492829268872474111552316881023148593251812956962224689170053791705166021595634815998895505077004689316537560648765655010493943768504741589993269272451933041375965345742847 rfl
  have hInt119 : (6020568892879262308203981293475736646976339160223148243521097011857128108388306335302705413243508008528643039896820609669577066242610728798172285824092077378071731739547773 : Int) * 1099511627776 ≤ (2996187371917 : Int) * 2209369669465158569159620407321847883020736198535348684577942906475749491128570262809857123272063954607574778542630438488408927446713555708342904029184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716540400592684457607303526298699289768923241573123995407889114770583469532935446810961618195059265291037217893864783477914983678208814118349634756732066958624034654257152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) + ((q11EdgeS000G019082F01LogUp - q11EdgeS000G019082F01LogDown) / q11EdgeS000G019082F01LogDown)) + ((q11EdgeS000G019082F01LogK : Rat) * L2.hi))) = N3.frac (2996187371917) 1099511627776 := root129_rup_cert (2996187371917 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082F01LogPositive.lo = N3.frac (2996187371915) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G019082F01LogPositive.hi = N3.frac (2996187371917) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996187371915 : Int) * 1099511627776 = (2996187371915 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) + ((q11EdgeS000G019082F01LogK : Rat) * L2.lo))) = q11EdgeS000G019082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996187371917 : Int) * 1099511627776 = (2996187371917 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082F01LogY * q11EdgeS000G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F01LogY) * q11EdgeS000G019082F01LogP6) / ((1 : Rat) - (q11EdgeS000G019082F01LogY ^ 2))))) + ((q11EdgeS000G019082F01LogUp - q11EdgeS000G019082F01LogDown) / q11EdgeS000G019082F01LogDown)) + ((q11EdgeS000G019082F01LogK : Rat) * L2.hi))) = q11EdgeS000G019082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082F01LogValue : QI := ⟨((2996187371915 : Rat) / 1099511627776), ((2996187371917 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F01LogValue_exact : logI q11EdgeS000G019082F01LogArgument = q11EdgeS000G019082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082F01LogArgument q11EdgeS000G019082F01LogK q11EdgeS000G019082F01LogPositive q11EdgeS000G019082F01LogValue q11EdgeS000G019082F01LogK_exact q11EdgeS000G019082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F01LogArgument = N3.frac (1490575549083192138431171043521687913304601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (1490575549083192138431171043521687913304601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490575549083192138431171043521687913304600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F01LogPositive.lo = N3.frac (2996187371915) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082F01LogPositive.hi = N3.frac (2996187371917) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082F01LogValue.lo = N3.frac (2996187371915) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082F01LogValue.hi = N3.frac (2996187371917) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996187371915 : Int) * 1099511627776 = (2996187371915 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082F01LogPositive.lo = q11EdgeS000G019082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996187371917 : Int) * 1099511627776 = (2996187371917 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082F01LogPositive.hi = q11EdgeS000G019082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082F01AtanMagnitude : Rat := ((1220844369854930007301 : Rat) / 10703909412500000000)
def q11EdgeS000G019082F01AtanReduced : Rat := ((10703909412500000000 : Rat) / 1220844369854930007301)
def q11EdgeS000G019082F01AtanRatio : Rat := ((10703909412500000000 : Rat) / 1220844369854930007301)
def q11EdgeS000G019082F01AtanDown : Rat := ((2410027263 : Rat) / 274877906944)
def q11EdgeS000G019082F01AtanUp : Rat := ((9640109053 : Rat) / 1099511627776)
def q11EdgeS000G019082F01AtanIndex : Nat := 0
theorem q11EdgeS000G019082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082F01AtanArgument = q11EdgeS000G019082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082F01AtanArgument = N3.frac (1220844369854930007301) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (1220844369854930007301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220844369854930007301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082F01AtanMagnitude = N3.frac (1220844369854930007301) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1220844369854930007301 : Int) * 10703909412500000000 = (1220844369854930007301 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082F01AtanArgument = q11EdgeS000G019082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082F01AtanMagnitude = q11EdgeS000G019082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G019082F01AtanMagnitude = N3.frac (1220844369854930007301) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (1220844369854930007301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210140460442430007300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (1220844369854930007301 : Int) = (10703909412500000000 : Int) * 1 * (1220844369854930007301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082F01AtanMagnitude) = N3.frac (10703909412500000000) (1220844369854930007301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082F01AtanReduced = N3.frac (10703909412500000000) (1220844369854930007301) := rfl
  have hInt14 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 1220844369854930007301 = (10703909412500000000 : Int) * 1220844369854930007301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082F01AtanMagnitude) = q11EdgeS000G019082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082F01AtanIndex_exact : atIdx q11EdgeS000G019082F01AtanReduced = q11EdgeS000G019082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G019082F01AtanReduced = N3.frac (10703909412500000000) (1220844369854930007301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1220844369854930007301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220844369854930007300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 1220844369854930007301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135213094554930007300 rfl
  have hBridge13 : q11EdgeS000G019082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082F01AtanIndex]
theorem q11EdgeS000G019082F01AtanRatio_exact : (q11EdgeS000G019082F01AtanReduced - (q11EdgeS000G019082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082F01AtanReduced * ((q11EdgeS000G019082F01AtanIndex : Rat) / 4)) = q11EdgeS000G019082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G019082F01AtanReduced = N3.frac (10703909412500000000) (1220844369854930007301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 1220844369854930007301) * (1220844369854930007301 : Int) = (10703909412500000000 : Int) * 1220844369854930007301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082F01AtanReduced - ((q11EdgeS000G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (1220844369854930007301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1220844369854930007301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082F01AtanReduced * ((q11EdgeS000G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082F01AtanReduced * ((q11EdgeS000G019082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (1220844369854930007301 : Int) = (10703909412500000000 : Int) * 1220844369854930007301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F01AtanReduced - ((q11EdgeS000G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F01AtanReduced * ((q11EdgeS000G019082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (1220844369854930007301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082F01AtanRatio = N3.frac (10703909412500000000) (1220844369854930007301) := rfl
  have hInt35 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1220844369854930007301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 1220844369854930007301 = (10703909412500000000 : Int) * 1220844369854930007301 := rfl
  have hBridge38 : ((q11EdgeS000G019082F01AtanReduced - ((q11EdgeS000G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F01AtanReduced * ((q11EdgeS000G019082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082F01AtanDown_exact : rdn q11EdgeS000G019082F01AtanRatio = q11EdgeS000G019082F01AtanDown := by
  have hBridge1 : q11EdgeS000G019082F01AtanRatio = N3.frac (10703909412500000000) (1220844369854930007301) := rfl
  have hInt2 : 0 < (1220844369854930007301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9640109052 : Int) * 1220844369854930007301 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782976151391203811348 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((9640109052 : Int)+1) * 1220844369854930007301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437868218463726195952 rfl
  have hBridge5 : (rdn q11EdgeS000G019082F01AtanRatio) = N3.frac (9640109052) 1099511627776 := root129_rdn_cert (9640109052 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9640109052 : Int) * 274877906944 = (2410027263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082F01AtanRatio) = q11EdgeS000G019082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082F01AtanUp_exact : rup q11EdgeS000G019082F01AtanRatio = q11EdgeS000G019082F01AtanUp := by
  have hBridge1 : q11EdgeS000G019082F01AtanRatio = N3.frac (10703909412500000000) (1220844369854930007301) := rfl
  have hInt2 : 0 < (1220844369854930007301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9640109053 : Int)-1) * 1220844369854930007301 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782976151391203811347 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (9640109053 : Int) * 1220844369854930007301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437868218463726195953 rfl
  have hBridge5 : (rup q11EdgeS000G019082F01AtanRatio) = N3.frac (9640109053) 1099511627776 := root129_rup_cert (9640109053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F01AtanUp = N3.frac (9640109053) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9640109053 : Int) * 1099511627776 = (9640109053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082F01AtanRatio) = q11EdgeS000G019082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082F01AtanH0 : Rat := ((135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931 : Rat) / (55 * 2 ^ 380))
def q11EdgeS000G019082F01AtanH1 : Rat := ((1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463 : Rat) / (165 * 2 ^ 304))
def q11EdgeS000G019082F01AtanH2 : Rat := ((4744690092898557338499049474034366280548088279491700754869519424155131 : Rat) / (55 * 2 ^ 228))
def q11EdgeS000G019082F01AtanH3 : Rat := ((62795144044999116904452304674114849705402778631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G019082F01AtanH4 : Rat := ((831084226902381928169975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G019082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F01AtanP1 : Rat := ((5808231408403271169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G019082F01AtanP2 : Rat := ((33735552093562247003615979539746626561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G019082F01AtanP3 : Rat := ((195943893249652973179087466656856704049720931945060919809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G019082F01AtanP4 : Rat := ((1138087475057452106808556195953764116048909035465951359257257321979590686721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G019082F01AtanP5 : Rat := ((6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G019082F01AtanP6 : Rat := ((38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G019082F01AtanH6_exact : hsum (-q11EdgeS000G019082F01AtanDown ^ 2) 6 0 = q11EdgeS000G019082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge8 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (-5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082F01AtanH5_exact : hsum (-q11EdgeS000G019082F01AtanDown ^ 2) 5 1 = q11EdgeS000G019082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge8 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (-5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5808231408403271169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH6)) = q11EdgeS000G019082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F01AtanDown ^ 2) 5 0 q11EdgeS000G019082F01AtanH6 q11EdgeS000G019082F01AtanH5 q11EdgeS000G019082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2556116c0e579dbc : q11EdgeS000G019082F01AtanH4 = N3.frac (831084226902381928169975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanH4_exact : hsum (-q11EdgeS000G019082F01AtanDown ^ 2) 4 2 = q11EdgeS000G019082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge8 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (-5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F01AtanH4 = N3.frac (831084226902381928169975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2556116c0e579dbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5808231408403271169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-5808231408403271169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH5) = N3.frac (-5808231408403271169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-5808231408403271169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831084226902381928169975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH5)) = N3.frac (831084226902381928169975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831084226902381928169975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831084226902381928169975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH5)) = q11EdgeS000G019082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F01AtanDown ^ 2) 4 1 q11EdgeS000G019082F01AtanH5 q11EdgeS000G019082F01AtanH4 q11EdgeS000G019082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4b57798e9837a70c : q11EdgeS000G019082F01AtanH3 = N3.frac (62795144044999116904452304674114849705402778631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanH3_exact : hsum (-q11EdgeS000G019082F01AtanDown ^ 2) 3 3 = q11EdgeS000G019082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge8 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (-5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F01AtanH3 = N3.frac (62795144044999116904452304674114849705402778631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4b57798e9837a70c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F01AtanH4 = N3.frac (831084226902381928169975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2556116c0e579dbc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5808231408403271169 : Int) * (831084226902381928169975 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-536347723302551730325425951848042205438975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH4) = N3.frac (-536347723302551730325425951848042205438975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-536347723302551730325425951848042205438975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62795144044999116904452304674114849705402778631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH4)) = N3.frac (62795144044999116904452304674114849705402778631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62795144044999116904452304674114849705402778631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62795144044999116904452304674114849705402778631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH4)) = q11EdgeS000G019082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F01AtanDown ^ 2) 3 2 q11EdgeS000G019082F01AtanH4 q11EdgeS000G019082F01AtanH3 q11EdgeS000G019082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b57eba70321c1589 : q11EdgeS000G019082F01AtanH2 = N3.frac (4744690092898557338499049474034366280548088279491700754869519424155131) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanH2_exact : hsum (-q11EdgeS000G019082F01AtanDown ^ 2) 2 4 = q11EdgeS000G019082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge8 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (-5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F01AtanH2 = N3.frac (4744690092898557338499049474034366280548088279491700754869519424155131) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b57eba70321c1589
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F01AtanH3 = N3.frac (62795144044999116904452304674114849705402778631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4b57798e9837a70c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5808231408403271169 : Int) * (62795144044999116904452304674114849705402778631 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-52104103991053072469036256217743602409827775088000360943195941377 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH3) = N3.frac (-52104103991053072469036256217743602409827775088000360943195941377) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-52104103991053072469036256217743602409827775088000360943195941377 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4744690092898557338499049474034366280548088279491700754869519424155131 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH3)) = N3.frac (4744690092898557338499049474034366280548088279491700754869519424155131) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4744690092898557338499049474034366280548088279491700754869519424155131 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4744690092898557338499049474034366280548088279491700754869519424155131 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH3)) = q11EdgeS000G019082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F01AtanDown ^ 2) 2 3 q11EdgeS000G019082F01AtanH3 q11EdgeS000G019082F01AtanH2 q11EdgeS000G019082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_37715b3dc8d78b6c : q11EdgeS000G019082F01AtanH1 = N3.frac (1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanH1_exact : hsum (-q11EdgeS000G019082F01AtanDown ^ 2) 1 5 = q11EdgeS000G019082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge8 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (-5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F01AtanH1 = N3.frac (1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_37715b3dc8d78b6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F01AtanH2 = N3.frac (4744690092898557338499049474034366280548088279491700754869519424155131) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b57eba70321c1589
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5808231408403271169 : Int) * (4744690092898557338499049474034366280548088279491700754869519424155131 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-27558258020713235211664986549542327088838219835431188120956268550458319279201694515718139 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH2) = N3.frac (-27558258020713235211664986549542327088838219835431188120956268550458319279201694515718139) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-27558258020713235211664986549542327088838219835431188120956268550458319279201694515718139 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH2)) = N3.frac (1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH2)) = q11EdgeS000G019082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F01AtanDown ^ 2) 1 4 q11EdgeS000G019082F01AtanH2 q11EdgeS000G019082F01AtanH1 q11EdgeS000G019082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4198486a73634da3 : q11EdgeS000G019082F01AtanH0 = N3.frac (135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanH0_exact : hsum (-q11EdgeS000G019082F01AtanDown ^ 2) 0 6 = q11EdgeS000G019082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge8 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (-5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F01AtanH0 = N3.frac (135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4198486a73634da3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F01AtanH1 = N3.frac (1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_37715b3dc8d78b6c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5808231408403271169 : Int) * (1792508984400285616210597210840604154744025671766517606995440726626204168833898696357842536463 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-3470435661012929384609043535608242673561124005754155512051737730541598296246114641491398640503528343967119711749 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH1) = N3.frac (-3470435661012929384609043535608242673561124005754155512051737730541598296246114641491398640503528343967119711749) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-3470435661012929384609043535608242673561124005754155512051737730541598296246114641491398640503528343967119711749 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH1)) = N3.frac (135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F01AtanDown ^ 2)) * q11EdgeS000G019082F01AtanH1)) = q11EdgeS000G019082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F01AtanDown ^ 2) 0 5 q11EdgeS000G019082F01AtanH1 q11EdgeS000G019082F01AtanH0 q11EdgeS000G019082F01AtanH1_exact hBridge33
theorem q11EdgeS000G019082F01AtanP0_exact : (q11EdgeS000G019082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_71065fc60796cd86 : q11EdgeS000G019082F01AtanP1 = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanP1_exact : (q11EdgeS000G019082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G019082F01AtanP1 = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_71065fc60796cd86
  have hBridge2 : q11EdgeS000G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge10 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5808231408403271169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F01AtanP0 * (q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5808231408403271169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (5808231408403271169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F01AtanP0 * (q11EdgeS000G019082F01AtanDown ^ 2)) = q11EdgeS000G019082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01AtanDown ^ 2) 0 q11EdgeS000G019082F01AtanP0 q11EdgeS000G019082F01AtanP1 q11EdgeS000G019082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4599d4c729aea778 : q11EdgeS000G019082F01AtanP2 = N3.frac (33735552093562247003615979539746626561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanP2_exact : (q11EdgeS000G019082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G019082F01AtanP2 = N3.frac (33735552093562247003615979539746626561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4599d4c729aea778
  have hBridge2 : q11EdgeS000G019082F01AtanP1 = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_71065fc60796cd86
  have hBridge3 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge10 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5808231408403271169 : Int) * (5808231408403271169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (33735552093562247003615979539746626561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F01AtanP1 * (q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (33735552093562247003615979539746626561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33735552093562247003615979539746626561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (33735552093562247003615979539746626561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F01AtanP1 * (q11EdgeS000G019082F01AtanDown ^ 2)) = q11EdgeS000G019082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01AtanDown ^ 2) 1 q11EdgeS000G019082F01AtanP1 q11EdgeS000G019082F01AtanP2 q11EdgeS000G019082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_28dde5be024c9600 : q11EdgeS000G019082F01AtanP3 = N3.frac (195943893249652973179087466656856704049720931945060919809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanP3_exact : (q11EdgeS000G019082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G019082F01AtanP3 = N3.frac (195943893249652973179087466656856704049720931945060919809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_28dde5be024c9600
  have hBridge2 : q11EdgeS000G019082F01AtanP2 = N3.frac (33735552093562247003615979539746626561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4599d4c729aea778
  have hBridge3 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge10 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33735552093562247003615979539746626561 : Int) * (5808231408403271169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (195943893249652973179087466656856704049720931945060919809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F01AtanP2 * (q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (195943893249652973179087466656856704049720931945060919809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195943893249652973179087466656856704049720931945060919809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (195943893249652973179087466656856704049720931945060919809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F01AtanP2 * (q11EdgeS000G019082F01AtanDown ^ 2)) = q11EdgeS000G019082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01AtanDown ^ 2) 2 q11EdgeS000G019082F01AtanP2 q11EdgeS000G019082F01AtanP3 q11EdgeS000G019082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_95176ea87bebceed : q11EdgeS000G019082F01AtanP4 = N3.frac (1138087475057452106808556195953764116048909035465951359257257321979590686721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanP4_exact : (q11EdgeS000G019082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G019082F01AtanP4 = N3.frac (1138087475057452106808556195953764116048909035465951359257257321979590686721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_95176ea87bebceed
  have hBridge2 : q11EdgeS000G019082F01AtanP3 = N3.frac (195943893249652973179087466656856704049720931945060919809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_28dde5be024c9600
  have hBridge3 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge10 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195943893249652973179087466656856704049720931945060919809 : Int) * (5808231408403271169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1138087475057452106808556195953764116048909035465951359257257321979590686721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F01AtanP3 * (q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (1138087475057452106808556195953764116048909035465951359257257321979590686721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1138087475057452106808556195953764116048909035465951359257257321979590686721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1138087475057452106808556195953764116048909035465951359257257321979590686721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F01AtanP3 * (q11EdgeS000G019082F01AtanDown ^ 2)) = q11EdgeS000G019082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01AtanDown ^ 2) 3 q11EdgeS000G019082F01AtanP3 q11EdgeS000G019082F01AtanP4 q11EdgeS000G019082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b479924bfc41a947 : q11EdgeS000G019082F01AtanP5 = N3.frac (6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanP5_exact : (q11EdgeS000G019082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G019082F01AtanP5 = N3.frac (6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b479924bfc41a947
  have hBridge2 : q11EdgeS000G019082F01AtanP4 = N3.frac (1138087475057452106808556195953764116048909035465951359257257321979590686721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_95176ea87bebceed
  have hBridge3 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge10 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1138087475057452106808556195953764116048909035465951359257257321979590686721 : Int) * (5808231408403271169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F01AtanP4 * (q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F01AtanP4 * (q11EdgeS000G019082F01AtanDown ^ 2)) = q11EdgeS000G019082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01AtanDown ^ 2) 4 q11EdgeS000G019082F01AtanP4 q11EdgeS000G019082F01AtanP5 q11EdgeS000G019082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c4960c6195fe606 : q11EdgeS000G019082F01AtanP6 = N3.frac (38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanP6_exact : (q11EdgeS000G019082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G019082F01AtanP6 = N3.frac (38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4c4960c6195fe606
  have hBridge2 : q11EdgeS000G019082F01AtanP5 = N3.frac (6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b479924bfc41a947
  have hBridge3 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2410027263 : Int) * (2410027263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5808231408403271169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F01AtanDown ^ 2) = (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanDown) := pow_two q11EdgeS000G019082F01AtanDown
  have hBridge10 : (q11EdgeS000G019082F01AtanDown ^ 2) = N3.frac (5808231408403271169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6610275418139067797711903793745854571003097848957619807345310193804640493565719663543490446849 : Int) * (5808231408403271169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F01AtanP5 * (q11EdgeS000G019082F01AtanDown ^ 2)) = N3.frac (38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F01AtanP5 * (q11EdgeS000G019082F01AtanDown ^ 2)) = q11EdgeS000G019082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F01AtanDown ^ 2) 5 q11EdgeS000G019082F01AtanP5 q11EdgeS000G019082F01AtanP6 q11EdgeS000G019082F01AtanP5_exact hBridge19
def q11EdgeS000G019082F01AtanSeries : QI := ⟨((320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Rat) / (715 * 2 ^ 494)), ((320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G019082F01AtanShifted : QI := ⟨((320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Rat) / (715 * 2 ^ 494)), ((320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G019082F01AtanPositive : QI := ⟨((1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251 : Rat) / (13637542724609375 * 2 ^ 494)), ((1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS000G019082F01AtanValue : QI := ⟨((858734482065 : Rat) / 549755813888), ((429367241033 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f5895237123f585a : q11EdgeS000G019082F01AtanSeries.lo = N3.frac (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0f48cb45f2b18e8 : q11EdgeS000G019082F01AtanSeries.hi = N3.frac (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanSeries_exact : atser q11EdgeS000G019082F01AtanRatio = q11EdgeS000G019082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082F01AtanRatio q11EdgeS000G019082F01AtanDown q11EdgeS000G019082F01AtanUp q11EdgeS000G019082F01AtanH0 q11EdgeS000G019082F01AtanP6 q11EdgeS000G019082F01AtanSeries
    q11EdgeS000G019082F01AtanDown_exact q11EdgeS000G019082F01AtanUp_exact q11EdgeS000G019082F01AtanH0_exact q11EdgeS000G019082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F01AtanDown = N3.frac (2410027263) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G019082F01AtanUp = N3.frac (9640109053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082F01AtanH0 = N3.frac (135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4198486a73634da3
  have hBridge7 : q11EdgeS000G019082F01AtanP6 = N3.frac (38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4c4960c6195fe606
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2410027263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2410027263 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (2410027263 : Int) * (135440925864445009362824591300708064212288042618219218765560206839364126991225415362095048852526393986928816596967931 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (326416323859274314928697523721539065955568802318814217735561303950786607633047412801148084531905475935577713639019596846702853 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanH0) = N3.frac (326416323859274314928697523721539065955568802318814217735561303950786607633047412801148084531905475935577713639019596846702853) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2410027263 : Int) * (38394009301831399989796575825662561457219984653365300198116464540324377959400248791381478534379786508233128596481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (92530609153289269804867669563893508150313171203051978175639980791354513745670906716212162701104568280961413877304135861503 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanP6) = N3.frac (92530609153289269804867669563893508150313171203051978175639980791354513745670906716212162701104568280961413877304135861503) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (92530609153289269804867669563893508150313171203051978175639980791354513745670906716212162701104568280961413877304135861503 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (92530609153289269804867669563893508150313171203051978175639980791354513745670906716212162701104568280961413877304135861503 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanP6) / (13 : Rat)) = N3.frac (92530609153289269804867669563893508150313171203051978175639980791354513745670906716212162701104568280961413877304135861503) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((326416323859274314928697523721539065955568802318814217735561303950786607633047412801148084531905475935577713639019596846702853 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (92530609153289269804867669563893508150313171203051978175639980791354513745670906716212162701104568280961413877304135861503 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanH0) - ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanP6) / (13 : Rat))) = N3.frac (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((326416323859274314928697523721539065955568802318814217735561303950786607633047412801148084531905475935577713639019596846702853 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (92530609153289269804867669563893508150313171203051978175639980791354513745670906716212162701104568280961413877304135861503 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (320623161508948543102884995372326110119631130241170387959616995550198236625083166387988483978876761675982386948263987782494544608406173052568630317769 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanH0) + ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanP6) / (13 : Rat))) = N3.frac (320623161508948543102884995372326110119631130241170387959616995550198236625083166387988483978876761675982386948263987782494544608406173052568630317769) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9640109053 : Int) * 274877906944 - (2410027263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G019082F01AtanUp - q11EdgeS000G019082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((320623161508948543102884995372326110119631130241170387959616995550198236625083166387988483978876761675982386948263987782494544608406173052568630317769 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanH0) + ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F01AtanUp - q11EdgeS000G019082F01AtanDown)) = N3.frac (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082F01AtanSeries.lo = N3.frac (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f5895237123f585a
  have hBridge52 : q11EdgeS000G019082F01AtanSeries.hi = N3.frac (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c0f48cb45f2b18e8
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanH0) - ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanP6) / (13 : Rat))) = q11EdgeS000G019082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanH0) + ((q11EdgeS000G019082F01AtanDown * q11EdgeS000G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F01AtanUp - q11EdgeS000G019082F01AtanDown)) = q11EdgeS000G019082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5e0eb06f2c6deded : q11EdgeS000G019082F01AtanShifted.lo = N3.frac (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5253438abebaa1d : q11EdgeS000G019082F01AtanShifted.hi = N3.frac (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanShifted_exact : atanS q11EdgeS000G019082F01AtanReduced = q11EdgeS000G019082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082F01AtanReduced q11EdgeS000G019082F01AtanRatio q11EdgeS000G019082F01AtanIndex q11EdgeS000G019082F01AtanSeries q11EdgeS000G019082F01AtanShifted
    q11EdgeS000G019082F01AtanIndex_exact q11EdgeS000G019082F01AtanRatio_exact q11EdgeS000G019082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F01AtanSeries.lo = N3.frac (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f5895237123f585a
  have hBridge5 : q11EdgeS000G019082F01AtanSeries.hi = N3.frac (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c0f48cb45f2b18e8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082F01AtanSeries.lo) = N3.frac (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082F01AtanSeries.hi) = N3.frac (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082F01AtanShifted.lo = N3.frac (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e0eb06f2c6deded
  have hBridge17 : q11EdgeS000G019082F01AtanShifted.hi = N3.frac (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5253438abebaa1d
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082F01AtanSeries.lo) = q11EdgeS000G019082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082F01AtanSeries.hi) = q11EdgeS000G019082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_df1835aa5ad3d9f5 : q11EdgeS000G019082F01AtanPositive.lo = N3.frac (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd1fc080483b653f : q11EdgeS000G019082F01AtanPositive.hi = N3.frac (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F01AtanPositive_exact : atanP q11EdgeS000G019082F01AtanMagnitude = q11EdgeS000G019082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082F01AtanMagnitude q11EdgeS000G019082F01AtanReduced q11EdgeS000G019082F01AtanShifted q11EdgeS000G019082F01AtanPositive
    q11EdgeS000G019082F01AtanReduced_exact q11EdgeS000G019082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F01AtanMagnitude = N3.frac (1220844369854930007301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (1220844369854930007301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210140460442430007300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082F01AtanShifted.lo = N3.frac (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e0eb06f2c6deded
  have hBridge24 : q11EdgeS000G019082F01AtanShifted.hi = N3.frac (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5253438abebaa1d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (320623161542208683126651966683863167568586217733193016624668669988679228139589220212057572950283264156644207708324480771197284910644716423094036976329 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F01AtanShifted.hi) = N3.frac (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (320623161508948543102884985193959103257811451705726735931331099015749404289365567067590596929880249652182648164926090660992033702650646549113685552439 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F01AtanShifted.lo) = N3.frac (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082F01AtanPositive.lo = N3.frac (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df1835aa5ad3d9f5
  have hBridge46 : q11EdgeS000G019082F01AtanPositive.hi = N3.frac (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd1fc080483b653f
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F01AtanShifted.hi) = q11EdgeS000G019082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F01AtanShifted.lo) = q11EdgeS000G019082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082F01AtanValue_exact : atanI q11EdgeS000G019082F01AtanArgument = q11EdgeS000G019082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082F01AtanArgument q11EdgeS000G019082F01AtanMagnitude q11EdgeS000G019082F01AtanPositive q11EdgeS000G019082F01AtanValue
    q11EdgeS000G019082F01AtanMagnitude_exact q11EdgeS000G019082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F01AtanArgument = N3.frac (1220844369854930007301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (1220844369854930007301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220844369854930007301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F01AtanPositive.lo = N3.frac (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df1835aa5ad3d9f5
  have hBridge10 : q11EdgeS000G019082F01AtanPositive.hi = N3.frac (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd1fc080483b653f
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1717468964130 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236754792202291839626076505786295357686566216290677075892786238969298003511238360992960932054634370122260497583364955013861182147434298964982577560815634576127819776 rfl
  have hInt13 : (1089539684933645308440464950501846170981998427091226839526528210816552794613479587720457728622751252016317176508991333405332076652833400536402457113765491916238548251 : Int) * 1099511627776 < ((1717468964130 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 460760899508937674573249125245615238754136181211027415627306644196995994381303019752669962848614617183763332339074337289340474918406677283141633639184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS000G019082F01AtanPositive.lo) = N3.frac (1717468964130) 1099511627776 := root129_rdn_cert (1717468964130 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1717468964132 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236754796036925121045486528007255131973065466134013945472335121303384924915373569799766699257327117287541254144246403965466331869343352694212698165495658191867871231 rfl
  have hInt17 : (1089539684934279695269967371594410803666344488497337516331770540609788890920762357532263681644829678038248714611273203153229330873398853030365905573653145588983075557 : Int) * 1099511627776 ≤ (1717468964132 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 460760895674304393153839103024655464467636931367690546047757761862909072977167810945864195645921870018482575778192888337735325196497623553911513034504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS000G019082F01AtanPositive.hi) = N3.frac (1717468964132) 1099511627776 := root129_rup_cert (1717468964132 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082F01AtanValue.lo = N3.frac (858734482065) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G019082F01AtanValue.hi = N3.frac (429367241033) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717468964130 : Int) * 549755813888 = (858734482065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082F01AtanPositive.lo) = q11EdgeS000G019082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717468964132 : Int) * 274877906944 = (429367241033 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082F01AtanPositive.hi) = q11EdgeS000G019082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082F01 : EV := ⟨⟨((807803744575 : Rat) / 549755813888), ((1615607489155 : Rat) / 1099511627776)⟩, ⟨((2996187371915 : Rat) / 2199023255552), ((2996187371917 : Rat) / 2199023255552)⟩, ⟨((858734482065 : Rat) / 549755813888), ((429367241033 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G019082F01AtU_exact : edge q11EdgeS000G019082F01U q11EdgeS000G019082Y = q11EdgeS000G019082F01 := by
  refine q11Edge082_exact q11EdgeS000G019082F01U q11EdgeS000G019082Y q11EdgeS000G019082F01LogArgument q11EdgeS000G019082F01AtanArgument q11EdgeS000G019082F01LogValue q11EdgeS000G019082F01AtanValue q11EdgeS000G019082F01
    q11EdgeS000G019082F01LogArgument_exact q11EdgeS000G019082F01AtanArgument_exact q11EdgeS000G019082F01LogValue_exact q11EdgeS000G019082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F01U = N3.frac (1220844369854930007301) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (1220844369854930007301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220844369854930007301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082F01LogValue.lo = N3.frac (2996187371915) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082F01LogValue.hi = N3.frac (2996187371917) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996187371915 : Int) * (2199023255552 : Int) = (2996187371915 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.lo) = N3.frac (2996187371915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996187371917 : Int) * (2199023255552 : Int) = (2996187371917 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.hi) = N3.frac (2996187371917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082F01AtanValue.lo = N3.frac (858734482065) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G019082F01AtanValue.hi = N3.frac (429367241033) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996187371915 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797164116363 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.lo) - (1 : Rat)) = N3.frac (797164116363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1220844369854930007301 : Int) * (797164116363 : Int) * (687348509770441661440317194240000 : Int) = (973213323312148833769314803566263 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.lo) - (1 : Rat))) = N3.frac (973213323312148833769314803566263) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (858734482065 : Int) * (1073982046516315096000495616 : Int) = (57448850658836662105078125 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082F01AtanValue.lo) = N3.frac (57448850658836662105078125) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((973213323312148833769314803566263 : Int) * 1073982046516315096000495616 + (57448850658836662105078125 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (1009980587733804297516564803566263 : Int) * 687348509770441661440317194240000 * 1073982046516315096000495616 := rfl
  have hBridge57 : ((q11EdgeS000G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F01AtanValue.lo)) = N3.frac (1009980587733804297516564803566263) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996187371917 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797164116365 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.hi) - (1 : Rat)) = N3.frac (797164116365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1220844369854930007301 : Int) * (797164116365 : Int) * (137469701954088332288063438848000 : Int) = (194642664662918104501804932716173 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.hi) - (1 : Rat))) = N3.frac (194642664662918104501804932716173) (137469701954088332288063438848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (429367241033 : Int) * (536991023258157548000247808 : Int) = (28724425329451780769453125 : Int) * 62513982790773449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082F01AtanValue.hi) = N3.frac (28724425329451780769453125) (536991023258157548000247808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137469701954088332288063438848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((194642664662918104501804932716173 : Int) * 536991023258157548000247808 + (28724425329451780769453125 : Int) * 137469701954088332288063438848000) * (137469701954088332288063438848000 : Int) = (201996117547257760378784932716173 : Int) * 137469701954088332288063438848000 * 536991023258157548000247808 := rfl
  have hBridge77 : ((q11EdgeS000G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F01AtanValue.hi)) = N3.frac (201996117547257760378784932716173) (137469701954088332288063438848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1615607489150 : Int) * 687348509770441661440317194240000 ≤ (1009980587733804297516564803566263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138846617317126727272278511321088 rfl
  have hInt80 : (1009980587733804297516564803566263 : Int) * 1099511627776 < ((1615607489150 : Int)+1) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548501892453314934168038682918911 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F01AtanValue.lo))) = N3.frac (1615607489150) 1099511627776 := root129_rdn_cert (1615607489150 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137469701954088332288063438848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1615607489155 : Int)-1) * 137469701954088332288063438848000 < (201996117547257760378784932716173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24238806080579425497909976629247 rfl
  have hInt84 : (201996117547257760378784932716173 : Int) * 1099511627776 ≤ (1615607489155 : Int) * 137469701954088332288063438848000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113230895873508906790153462218752 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F01AtanValue.hi))) = N3.frac (1615607489155) 1099511627776 := root129_rup_cert (1615607489155 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082F01.g.lo = N3.frac (807803744575) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1615607489150 : Int) * 549755813888 = (807803744575 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F01AtanValue.lo))) = q11EdgeS000G019082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082F01.g.hi = N3.frac (1615607489155) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1615607489155 : Int) * 1099511627776 = (1615607489155 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F01AtanValue.hi))) = q11EdgeS000G019082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082F01.l.lo = N3.frac (2996187371915) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996187371915 : Int) * 2199023255552 = (2996187371915 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.lo) = q11EdgeS000G019082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082F01.l.hi = N3.frac (2996187371917) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996187371917 : Int) * 2199023255552 = (2996187371917 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F01LogValue.hi) = q11EdgeS000G019082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082F01.a.lo = N3.frac (858734482065) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858734482065 : Int) * 549755813888 = (858734482065 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G019082F01AtanValue.lo = q11EdgeS000G019082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082F01.a.hi = N3.frac (429367241033) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429367241033 : Int) * 274877906944 = (429367241033 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G019082F01AtanValue.hi = q11EdgeS000G019082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082F01_exact : edge (q11EdgeS000G019082X + frequencyEdge 1) q11EdgeS000G019082Y = q11EdgeS000G019082F01 := by
  rw [q11EdgeS000G019082F01U_exact]
  exact q11EdgeS000G019082F01AtU_exact

end Li2Lean.P0.Q11Data
end
