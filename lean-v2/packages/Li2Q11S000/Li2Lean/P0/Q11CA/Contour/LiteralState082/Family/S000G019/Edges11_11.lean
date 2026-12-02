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
def q11EdgeS000G019082F02U : Rat := ((1533414283808797252301 : Rat) / 312569913953867245000)
def q11EdgeS000G019082F02LogArgument : Rat := ((2351473939465557613208325275695647449794601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082F02AtanArgument : Rat := ((1533414283808797252301 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082F02U_exact : q11EdgeS000G019082X + frequencyEdge 2 = q11EdgeS000G019082F02U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 2 + (5 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (1533414283808797252301 : Int) * 312569913953867245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G019082X + frequencyEdge 2) = N3.frac (1533414283808797252301) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082F02U = N3.frac (1533414283808797252301) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1533414283808797252301 : Int) * 312569913953867245000 = (1533414283808797252301 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X + frequencyEdge 2) = q11EdgeS000G019082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082F02LogArgument_exact : q11EdgeS000G019082F02U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082F02LogArgument := by
  have hBridge1 : q11EdgeS000G019082F02U = N3.frac (1533414283808797252301) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1533414283808797252301 : Int) * (1533414283808797252301 : Int) * (97699951109127973476262091083890025000000 : Int) = (2351359365788846607113169025695647449794601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082F02U * q11EdgeS000G019082F02U) = N3.frac (2351359365788846607113169025695647449794601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02U ^ 2) = (q11EdgeS000G019082F02U * q11EdgeS000G019082F02U) := pow_two q11EdgeS000G019082F02U
  have hBridge8 : (q11EdgeS000G019082F02U ^ 2) = N3.frac (2351359365788846607113169025695647449794601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2351359365788846607113169025695647449794601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (2351473939465557613208325275695647449794601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082F02U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (2351473939465557613208325275695647449794601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082F02LogArgument = N3.frac (2351473939465557613208325275695647449794601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2351473939465557613208325275695647449794601 : Int) * 97699951109127973476262091083890025000000 = (2351473939465557613208325275695647449794601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082F02U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082F02AtanArgument_exact : q11EdgeS000G019082F02U / q11EdgeS000G019082Y = q11EdgeS000G019082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G019082F02U = N3.frac (1533414283808797252301) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1533414283808797252301 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (1533414283808797252301 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082F02U / q11EdgeS000G019082Y) = N3.frac (1533414283808797252301) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082F02AtanArgument = N3.frac (1533414283808797252301) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1533414283808797252301 : Int) * 10703909412500000000 = (1533414283808797252301 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082F02U / q11EdgeS000G019082Y) = q11EdgeS000G019082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082F02LogK : Int := 5
def q11EdgeS000G019082F02LogDown : Rat := ((826981266847 : Rat) / 1099511627776)
def q11EdgeS000G019082F02LogUp : Rat := ((25843164589 : Rat) / 34359738368)
def q11EdgeS000G019082F02LogY : Rat := ((-272530360929 : Rat) / 1926492894623)
theorem q11EdgeS000G019082F02LogK_exact : logRed q11EdgeS000G019082F02LogArgument = q11EdgeS000G019082F02LogK := by
  have hBridge1 : q11EdgeS000G019082F02LogArgument = N3.frac (2351473939465557613208325275695647449794601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9536025209894234438877959272915596634599 : Int) * 2351473939465557613208325275695647449794601 + (229516130894540941181811098006400629553976 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082F02LogArgument.num = (2351473939465557613208325275695647449794601 : Int) ∧ q11EdgeS000G019082F02LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (-9536025209894234438877959272915596634599) (229516130894540941181811098006400629553976) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2351473939465557613208325275695647449794601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2351473939465557613208325275695647449794601 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2351473939465557613208325275695647449794601 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2351473939465557613208325275695647449794601 : Int) * 1 * (1563199217746047575620193457342240400000000 : Int) = (2351473939465557613208325275695647449794601 : Int) * 97699951109127973476262091083890025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082F02LogArgument / pow2z (4 : Int)) = N3.frac (2351473939465557613208325275695647449794601) (1563199217746047575620193457342240400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1563199217746047575620193457342240400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563199217746047575620193457342240399999999 rfl
  have hInt41 : (4 : Int) * 1563199217746047575620193457342240400000000 < (2351473939465557613208325275695647449794601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801624947412482537144201997717980749383802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G019082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G019082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2351473939465557613208325275695647449794601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G019082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G019082F02LogDown_exact : rdn (q11EdgeS000G019082F02LogArgument / pow2z q11EdgeS000G019082F02LogK) = q11EdgeS000G019082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogArgument = N3.frac (2351473939465557613208325275695647449794601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126398435492095151240386914684480800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2351473939465557613208325275695647449794601 : Int) * 1 * (3126398435492095151240386914684480800000000 : Int) = (2351473939465557613208325275695647449794601 : Int) * 97699951109127973476262091083890025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F02LogArgument / pow2z q11EdgeS000G019082F02LogK) = N3.frac (2351473939465557613208325275695647449794601) (3126398435492095151240386914684480800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126398435492095151240386914684480800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826981266847 : Int) * 3126398435492095151240386914684480800000000 ≤ (2351473939465557613208325275695647449794601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2886882759153887538791659007436944766437376 rfl
  have hInt18 : (2351473939465557613208325275695647449794601 : Int) * 1099511627776 < ((826981266847 : Int)+1) * 3126398435492095151240386914684480800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239515676338207612448727907247536033562623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082F02LogArgument / pow2z q11EdgeS000G019082F02LogK)) = N3.frac (826981266847) 1099511627776 := root129_rdn_cert (826981266847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F02LogDown = N3.frac (826981266847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826981266847 : Int) * 1099511627776 = (826981266847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082F02LogArgument / pow2z q11EdgeS000G019082F02LogK)) = q11EdgeS000G019082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F02LogUp_exact : rup (q11EdgeS000G019082F02LogArgument / pow2z q11EdgeS000G019082F02LogK) = q11EdgeS000G019082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogArgument = N3.frac (2351473939465557613208325275695647449794601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126398435492095151240386914684480800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2351473939465557613208325275695647449794601 : Int) * 1 * (3126398435492095151240386914684480800000000 : Int) = (2351473939465557613208325275695647449794601 : Int) * 97699951109127973476262091083890025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F02LogArgument / pow2z q11EdgeS000G019082F02LogK) = N3.frac (2351473939465557613208325275695647449794601) (3126398435492095151240386914684480800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126398435492095151240386914684480800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826981266848 : Int)-1) * 3126398435492095151240386914684480800000000 < (2351473939465557613208325275695647449794601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2886882759153887538791659007436944766437375 rfl
  have hInt18 : (2351473939465557613208325275695647449794601 : Int) * 1099511627776 ≤ (826981266848 : Int) * 3126398435492095151240386914684480800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239515676338207612448727907247536033562624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082F02LogArgument / pow2z q11EdgeS000G019082F02LogK)) = N3.frac (826981266848) 1099511627776 := root129_rup_cert (826981266848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F02LogUp = N3.frac (25843164589) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826981266848 : Int) * 34359738368 = (25843164589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082F02LogArgument / pow2z q11EdgeS000G019082F02LogK)) = q11EdgeS000G019082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F02LogY_exact : logCoordinate q11EdgeS000G019082F02LogDown = q11EdgeS000G019082F02LogY := by
  have hBridge1 : q11EdgeS000G019082F02LogDown = N3.frac (826981266847) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826981266847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272530360929 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082F02LogDown - (1 : Rat)) = N3.frac (-272530360929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826981266847 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926492894623 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082F02LogDown + (1 : Rat)) = N3.frac (1926492894623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272530360929 : Int) * 1099511627776 * (1926492894623 : Int) = (-272530360929 : Int) * 1099511627776 * (1926492894623 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082F02LogDown - (1 : Rat)) / (q11EdgeS000G019082F02LogDown + (1 : Rat))) = N3.frac (-272530360929) (1926492894623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082F02LogDown = ((q11EdgeS000G019082F02LogDown - (1 : Rat)) / (q11EdgeS000G019082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082F02LogDown = N3.frac (-272530360929) (1926492894623) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt23 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272530360929 : Int) * 1926492894623 = (-272530360929 : Int) * 1926492894623 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082F02LogDown = q11EdgeS000G019082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082F02LogH0 : Rat := ((272933814244712744326494090964281536150288909195559641878136405165422085961759327599955411338315253533566550133980032760290828 : Rat) / 271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865)
def q11EdgeS000G019082F02LogH1 : Rat := ((73936432753353396843779597199678144776865669221400417327741582286967533101437632453777221643106701729 : Rat) / 219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555)
def q11EdgeS000G019082F02LogH2 : Rat := ((3993521724376573867435765362808579470985933571117293839429874735793447877728 : Rat) / 19681817428775737732535477446270516393659751871728776048323440254657467235265)
def q11EdgeS000G019082F02LogH3 : Rat := ((153914327847557142543593111046515564714866784311735 : Rat) / 1060621365509861120134436281757384285648156499473357)
def q11EdgeS000G019082F02LogH4 : Rat := ((41493578782014778293120788 : Rat) / 367426112430257632848900771)
def q11EdgeS000G019082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F02LogP1 : Rat := ((74272797628091009743041 : Rat) / 3711374873032905382312129)
def q11EdgeS000G019082F02LogP2 : Rat := ((5516448467503361522838129231386824388847927681 : Rat) / 13774303448180014547200471191654341372053980512641)
def q11EdgeS000G019082F02LogP3 : Rat := ((409722060652669955353004671775902018212862578437794382432273161017921 : Rat) / 51121603711105812292299941418884458165350004861633184541099844817292122689)
def q11EdgeS000G019082F02LogP4 : Rat := ((30431203694620185891267739797937391863506309902698124478372131278247859379261149808206037761 : Rat) / 189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881)
def q11EdgeS000G019082F02LogP5 : Rat := ((2260210633589740515054545363329221448257081085199453603966813039325721497929673936422292915358958268837813352971201 : Rat) / 704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649)
def q11EdgeS000G019082F02LogP6 : Rat := ((167872166985470157640660273239785978130810927187298106370475066598681539423820415397347609288636748327378983473590515976069455636883162241 : Rat) / 2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721)
theorem q11EdgeS000G019082F02LogH6_exact : hsum (q11EdgeS000G019082F02LogY ^ 2) 6 0 = q11EdgeS000G019082F02LogH6 := by
  have hBridge1 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt2 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge6 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge8 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082F02LogH5_exact : hsum (q11EdgeS000G019082F02LogY ^ 2) 5 1 = q11EdgeS000G019082F02LogH5 := by
  have hBridge1 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt2 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge6 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge8 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74272797628091009743041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711374873032905382312129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH6)) = q11EdgeS000G019082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 5 0 q11EdgeS000G019082F02LogH6 q11EdgeS000G019082F02LogH5 q11EdgeS000G019082F02LogH6_exact hBridge32
theorem q11EdgeS000G019082F02LogH4_exact : hsum (q11EdgeS000G019082F02LogY ^ 2) 4 2 = q11EdgeS000G019082F02LogH4 := by
  have hBridge1 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt2 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge6 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge8 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogH4 = N3.frac (41493578782014778293120788) (367426112430257632848900771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40825123603361959205433419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74272797628091009743041 : Int) * (1 : Int) * (40825123603361959205433419 : Int) = (74272797628091009743041 : Int) * 3711374873032905382312129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH5) = N3.frac (74272797628091009743041) (40825123603361959205433419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40825123603361959205433419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367426112430257632848900771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40825123603361959205433419 + (74272797628091009743041 : Int) * 9) * (367426112430257632848900771 : Int) = (41493578782014778293120788 : Int) * 9 * 40825123603361959205433419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH5)) = N3.frac (41493578782014778293120788) (367426112430257632848900771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367426112430257632848900771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367426112430257632848900771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41493578782014778293120788 : Int) * 367426112430257632848900771 = (41493578782014778293120788 : Int) * 367426112430257632848900771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH5)) = q11EdgeS000G019082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 4 1 q11EdgeS000G019082F02LogH5 q11EdgeS000G019082F02LogH4 q11EdgeS000G019082F02LogH5_exact hBridge32
theorem q11EdgeS000G019082F02LogH3_exact : hsum (q11EdgeS000G019082F02LogY ^ 2) 3 3 = q11EdgeS000G019082F02LogH3 := by
  have hBridge1 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt2 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge6 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge8 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogH3 = N3.frac (153914327847557142543593111046515564714866784311735) (1060621365509861120134436281757384285648156499473357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F02LogH4 = N3.frac (41493578782014778293120788) (367426112430257632848900771) := rfl
  have hInt19 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367426112430257632848900771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151517337929980160019205183108197755092593785639051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74272797628091009743041 : Int) * (41493578782014778293120788 : Int) * (151517337929980160019205183108197755092593785639051 : Int) = (342427131082426074912561134045401374610428381812 : Int) * 3711374873032905382312129 * 367426112430257632848900771 := rfl
  have hBridge23 : ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH4) = N3.frac (342427131082426074912561134045401374610428381812) (151517337929980160019205183108197755092593785639051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151517337929980160019205183108197755092593785639051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1060621365509861120134436281757384285648156499473357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151517337929980160019205183108197755092593785639051 + (342427131082426074912561134045401374610428381812 : Int) * 7) * (1060621365509861120134436281757384285648156499473357 : Int) = (153914327847557142543593111046515564714866784311735 : Int) * 7 * 151517337929980160019205183108197755092593785639051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH4)) = N3.frac (153914327847557142543593111046515564714866784311735) (1060621365509861120134436281757384285648156499473357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1060621365509861120134436281757384285648156499473357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1060621365509861120134436281757384285648156499473357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153914327847557142543593111046515564714866784311735 : Int) * 1060621365509861120134436281757384285648156499473357 = (153914327847557142543593111046515564714866784311735 : Int) * 1060621365509861120134436281757384285648156499473357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH4)) = q11EdgeS000G019082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 3 2 q11EdgeS000G019082F02LogH4 q11EdgeS000G019082F02LogH3 q11EdgeS000G019082F02LogH4_exact hBridge32
theorem q11EdgeS000G019082F02LogH2_exact : hsum (q11EdgeS000G019082F02LogY ^ 2) 2 4 = q11EdgeS000G019082F02LogH2 := by
  have hBridge1 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt2 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge6 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge8 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogH2 = N3.frac (3993521724376573867435765362808579470985933571117293839429874735793447877728) (19681817428775737732535477446270516393659751871728776048323440254657467235265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F02LogH3 = N3.frac (153914327847557142543593111046515564714866784311735) (1060621365509861120134436281757384285648156499473357) := rfl
  have hInt19 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1060621365509861120134436281757384285648156499473357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3936363485755147546507095489254103278731950374345755209664688050931493447053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74272797628091009743041 : Int) * (153914327847557142543593111046515564714866784311735 : Int) * (3936363485755147546507095489254103278731950374345755209664688050931493447053 : Int) = (11431647724285264185733974710895238450796639354307725953037336972390886135 : Int) * 3711374873032905382312129 * 1060621365509861120134436281757384285648156499473357 := rfl
  have hBridge23 : ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH3) = N3.frac (11431647724285264185733974710895238450796639354307725953037336972390886135) (3936363485755147546507095489254103278731950374345755209664688050931493447053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3936363485755147546507095489254103278731950374345755209664688050931493447053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19681817428775737732535477446270516393659751871728776048323440254657467235265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3936363485755147546507095489254103278731950374345755209664688050931493447053 + (11431647724285264185733974710895238450796639354307725953037336972390886135 : Int) * 5) * (19681817428775737732535477446270516393659751871728776048323440254657467235265 : Int) = (3993521724376573867435765362808579470985933571117293839429874735793447877728 : Int) * 5 * 3936363485755147546507095489254103278731950374345755209664688050931493447053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH3)) = N3.frac (3993521724376573867435765362808579470985933571117293839429874735793447877728) (19681817428775737732535477446270516393659751871728776048323440254657467235265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19681817428775737732535477446270516393659751871728776048323440254657467235265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19681817428775737732535477446270516393659751871728776048323440254657467235265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3993521724376573867435765362808579470985933571117293839429874735793447877728 : Int) * 19681817428775737732535477446270516393659751871728776048323440254657467235265 = (3993521724376573867435765362808579470985933571117293839429874735793447877728 : Int) * 19681817428775737732535477446270516393659751871728776048323440254657467235265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH3)) = q11EdgeS000G019082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 2 3 q11EdgeS000G019082F02LogH3 q11EdgeS000G019082F02LogH2 q11EdgeS000G019082F02LogH3_exact hBridge32
theorem q11EdgeS000G019082F02LogH1_exact : hsum (q11EdgeS000G019082F02LogY ^ 2) 1 5 = q11EdgeS000G019082F02LogH1 := by
  have hBridge1 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt2 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge6 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge8 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogH1 = N3.frac (73936432753353396843779597199678144776865669221400417327741582286967533101437632453777221643106701729) (219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F02LogH2 = N3.frac (3993521724376573867435765362808579470985933571117293839429874735793447877728) (19681817428775737732535477446270516393659751871728776048323440254657467235265) := rfl
  have hInt19 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19681817428775737732535477446270516393659751871728776048323440254657467235265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73046602660779377899661555009793838060803861465246505021592925006285809519104128818119859286906029185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74272797628091009743041 : Int) * (3993521724376573867435765362808579470985933571117293839429874735793447877728 : Int) * (73046602660779377899661555009793838060803861465246505021592925006285809519104128818119859286906029185 : Int) = (296610030858006314706014063294768905353935918717970768716219093560574527444501211885787452066890848 : Int) * 3711374873032905382312129 * 19681817428775737732535477446270516393659751871728776048323440254657467235265 := rfl
  have hBridge23 : ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH2) = N3.frac (296610030858006314706014063294768905353935918717970768716219093560574527444501211885787452066890848) (73046602660779377899661555009793838060803861465246505021592925006285809519104128818119859286906029185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73046602660779377899661555009793838060803861465246505021592925006285809519104128818119859286906029185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73046602660779377899661555009793838060803861465246505021592925006285809519104128818119859286906029185 + (296610030858006314706014063294768905353935918717970768716219093560574527444501211885787452066890848 : Int) * 3) * (219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555 : Int) = (73936432753353396843779597199678144776865669221400417327741582286967533101437632453777221643106701729 : Int) * 3 * 73046602660779377899661555009793838060803861465246505021592925006285809519104128818119859286906029185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH2)) = N3.frac (73936432753353396843779597199678144776865669221400417327741582286967533101437632453777221643106701729) (219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73936432753353396843779597199678144776865669221400417327741582286967533101437632453777221643106701729 : Int) * 219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555 = (73936432753353396843779597199678144776865669221400417327741582286967533101437632453777221643106701729 : Int) * 219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH2)) = q11EdgeS000G019082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 1 4 q11EdgeS000G019082F02LogH2 q11EdgeS000G019082F02LogH1 q11EdgeS000G019082F02LogH2_exact hBridge32
theorem q11EdgeS000G019082F02LogH0_exact : hsum (q11EdgeS000G019082F02LogY ^ 2) 0 6 = q11EdgeS000G019082F02LogH0 := by
  have hBridge1 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt2 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge6 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge8 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F02LogH0 = N3.frac (272933814244712744326494090964281536150288909195559641878136405165422085961759327599955411338315253533566550133980032760290828) (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F02LogH1 = N3.frac (73936432753353396843779597199678144776865669221400417327741582286967533101437632453777221643106701729) (219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555) := rfl
  have hInt19 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74272797628091009743041 : Int) * (73936432753353396843779597199678144776865669221400417327741582286967533101437632453777221643106701729 : Int) * (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 : Int) = (1830488569077592205963555607408289078435670085781969221258436415333205644378085381137837382670623788660057581181767106805963 : Int) * 3711374873032905382312129 * 219139807982338133698984665029381514182411584395739515064778775018857428557312386454359577860718087555 := rfl
  have hBridge23 : ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH1) = N3.frac (1830488569077592205963555607408289078435670085781969221258436415333205644378085381137837382670623788660057581181767106805963) (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 + (1830488569077592205963555607408289078435670085781969221258436415333205644378085381137837382670623788660057581181767106805963 : Int) * 1) * (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 : Int) = (272933814244712744326494090964281536150288909195559641878136405165422085961759327599955411338315253533566550133980032760290828 : Int) * 1 * 271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH1)) = N3.frac (272933814244712744326494090964281536150288909195559641878136405165422085961759327599955411338315253533566550133980032760290828) (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272933814244712744326494090964281536150288909195559641878136405165422085961759327599955411338315253533566550133980032760290828 : Int) * 271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 = (272933814244712744326494090964281536150288909195559641878136405165422085961759327599955411338315253533566550133980032760290828 : Int) * 271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F02LogY ^ 2) * q11EdgeS000G019082F02LogH1)) = q11EdgeS000G019082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 0 5 q11EdgeS000G019082F02LogH1 q11EdgeS000G019082F02LogH0 q11EdgeS000G019082F02LogH1_exact hBridge32
theorem q11EdgeS000G019082F02LogP0_exact : (q11EdgeS000G019082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F02LogP0 := by
  have hBridge1 : q11EdgeS000G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082F02LogP1_exact : (q11EdgeS000G019082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F02LogP1 := by
  have hBridge1 : q11EdgeS000G019082F02LogP1 = N3.frac (74272797628091009743041) (3711374873032905382312129) := rfl
  have hBridge2 : q11EdgeS000G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt4 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge8 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge10 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74272797628091009743041 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1 * 3711374873032905382312129 := rfl
  have hBridge15 : (q11EdgeS000G019082F02LogP0 * (q11EdgeS000G019082F02LogY ^ 2)) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74272797628091009743041 : Int) * 3711374873032905382312129 = (74272797628091009743041 : Int) * 3711374873032905382312129 := rfl
  have hBridge19 : (q11EdgeS000G019082F02LogP0 * (q11EdgeS000G019082F02LogY ^ 2)) = q11EdgeS000G019082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 0 q11EdgeS000G019082F02LogP0 q11EdgeS000G019082F02LogP1 q11EdgeS000G019082F02LogP0_exact hBridge19
theorem q11EdgeS000G019082F02LogP2_exact : (q11EdgeS000G019082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F02LogP2 := by
  have hBridge1 : q11EdgeS000G019082F02LogP2 = N3.frac (5516448467503361522838129231386824388847927681) (13774303448180014547200471191654341372053980512641) := rfl
  have hBridge2 : q11EdgeS000G019082F02LogP1 = N3.frac (74272797628091009743041) (3711374873032905382312129) := rfl
  have hBridge3 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt4 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge8 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge10 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge9.trans hBridge8
  have hInt11 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13774303448180014547200471191654341372053980512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74272797628091009743041 : Int) * (74272797628091009743041 : Int) * (13774303448180014547200471191654341372053980512641 : Int) = (5516448467503361522838129231386824388847927681 : Int) * 3711374873032905382312129 * 3711374873032905382312129 := rfl
  have hBridge15 : (q11EdgeS000G019082F02LogP1 * (q11EdgeS000G019082F02LogY ^ 2)) = N3.frac (5516448467503361522838129231386824388847927681) (13774303448180014547200471191654341372053980512641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13774303448180014547200471191654341372053980512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13774303448180014547200471191654341372053980512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5516448467503361522838129231386824388847927681 : Int) * 13774303448180014547200471191654341372053980512641 = (5516448467503361522838129231386824388847927681 : Int) * 13774303448180014547200471191654341372053980512641 := rfl
  have hBridge19 : (q11EdgeS000G019082F02LogP1 * (q11EdgeS000G019082F02LogY ^ 2)) = q11EdgeS000G019082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 1 q11EdgeS000G019082F02LogP1 q11EdgeS000G019082F02LogP2 q11EdgeS000G019082F02LogP1_exact hBridge19
theorem q11EdgeS000G019082F02LogP3_exact : (q11EdgeS000G019082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F02LogP3 := by
  have hBridge1 : q11EdgeS000G019082F02LogP3 = N3.frac (409722060652669955353004671775902018212862578437794382432273161017921) (51121603711105812292299941418884458165350004861633184541099844817292122689) := rfl
  have hBridge2 : q11EdgeS000G019082F02LogP2 = N3.frac (5516448467503361522838129231386824388847927681) (13774303448180014547200471191654341372053980512641) := rfl
  have hBridge3 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt4 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge8 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge10 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge9.trans hBridge8
  have hInt11 : (13774303448180014547200471191654341372053980512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51121603711105812292299941418884458165350004861633184541099844817292122689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5516448467503361522838129231386824388847927681 : Int) * (74272797628091009743041 : Int) * (51121603711105812292299941418884458165350004861633184541099844817292122689 : Int) = (409722060652669955353004671775902018212862578437794382432273161017921 : Int) * 13774303448180014547200471191654341372053980512641 * 3711374873032905382312129 := rfl
  have hBridge15 : (q11EdgeS000G019082F02LogP2 * (q11EdgeS000G019082F02LogY ^ 2)) = N3.frac (409722060652669955353004671775902018212862578437794382432273161017921) (51121603711105812292299941418884458165350004861633184541099844817292122689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51121603711105812292299941418884458165350004861633184541099844817292122689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51121603711105812292299941418884458165350004861633184541099844817292122689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409722060652669955353004671775902018212862578437794382432273161017921 : Int) * 51121603711105812292299941418884458165350004861633184541099844817292122689 = (409722060652669955353004671775902018212862578437794382432273161017921 : Int) * 51121603711105812292299941418884458165350004861633184541099844817292122689 := rfl
  have hBridge19 : (q11EdgeS000G019082F02LogP2 * (q11EdgeS000G019082F02LogY ^ 2)) = q11EdgeS000G019082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 2 q11EdgeS000G019082F02LogP2 q11EdgeS000G019082F02LogP3 q11EdgeS000G019082F02LogP2_exact hBridge19
theorem q11EdgeS000G019082F02LogP4_exact : (q11EdgeS000G019082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F02LogP4 := by
  have hBridge1 : q11EdgeS000G019082F02LogP4 = N3.frac (30431203694620185891267739797937391863506309902698124478372131278247859379261149808206037761) (189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881) := rfl
  have hBridge2 : q11EdgeS000G019082F02LogP3 = N3.frac (409722060652669955353004671775902018212862578437794382432273161017921) (51121603711105812292299941418884458165350004861633184541099844817292122689) := rfl
  have hBridge3 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt4 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge8 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge10 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge9.trans hBridge8
  have hInt11 : (51121603711105812292299941418884458165350004861633184541099844817292122689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409722060652669955353004671775902018212862578437794382432273161017921 : Int) * (74272797628091009743041 : Int) * (189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881 : Int) = (30431203694620185891267739797937391863506309902698124478372131278247859379261149808206037761 : Int) * 51121603711105812292299941418884458165350004861633184541099844817292122689 * 3711374873032905382312129 := rfl
  have hBridge15 : (q11EdgeS000G019082F02LogP3 * (q11EdgeS000G019082F02LogY ^ 2)) = N3.frac (30431203694620185891267739797937391863506309902698124478372131278247859379261149808206037761) (189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30431203694620185891267739797937391863506309902698124478372131278247859379261149808206037761 : Int) * 189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881 = (30431203694620185891267739797937391863506309902698124478372131278247859379261149808206037761 : Int) * 189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881 := rfl
  have hBridge19 : (q11EdgeS000G019082F02LogP3 * (q11EdgeS000G019082F02LogY ^ 2)) = q11EdgeS000G019082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 3 q11EdgeS000G019082F02LogP3 q11EdgeS000G019082F02LogP4 q11EdgeS000G019082F02LogP3_exact hBridge19
theorem q11EdgeS000G019082F02LogP5_exact : (q11EdgeS000G019082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F02LogP5 := by
  have hBridge1 : q11EdgeS000G019082F02LogP5 = N3.frac (2260210633589740515054545363329221448257081085199453603966813039325721497929673936422292915358958268837813352971201) (704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649) := rfl
  have hBridge2 : q11EdgeS000G019082F02LogP4 = N3.frac (30431203694620185891267739797937391863506309902698124478372131278247859379261149808206037761) (189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881) := rfl
  have hBridge3 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt4 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge8 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge10 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge9.trans hBridge8
  have hInt11 : (189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30431203694620185891267739797937391863506309902698124478372131278247859379261149808206037761 : Int) * (74272797628091009743041 : Int) * (704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649 : Int) = (2260210633589740515054545363329221448257081085199453603966813039325721497929673936422292915358958268837813352971201 : Int) * 189731435482543838700419623402061917041048990818822090965176428587755349400270464462648985160794881 * 3711374873032905382312129 := rfl
  have hBridge15 : (q11EdgeS000G019082F02LogP4 * (q11EdgeS000G019082F02LogY ^ 2)) = N3.frac (2260210633589740515054545363329221448257081085199453603966813039325721497929673936422292915358958268837813352971201) (704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2260210633589740515054545363329221448257081085199453603966813039325721497929673936422292915358958268837813352971201 : Int) * 704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649 = (2260210633589740515054545363329221448257081085199453603966813039325721497929673936422292915358958268837813352971201 : Int) * 704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649 := rfl
  have hBridge19 : (q11EdgeS000G019082F02LogP4 * (q11EdgeS000G019082F02LogY ^ 2)) = q11EdgeS000G019082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 4 q11EdgeS000G019082F02LogP4 q11EdgeS000G019082F02LogP5 q11EdgeS000G019082F02LogP4_exact hBridge19
theorem q11EdgeS000G019082F02LogP6_exact : (q11EdgeS000G019082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F02LogP6 := by
  have hBridge1 : q11EdgeS000G019082F02LogP6 = N3.frac (167872166985470157640660273239785978130810927187298106370475066598681539423820415397347609288636748327378983473590515976069455636883162241) (2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721) := rfl
  have hBridge2 : q11EdgeS000G019082F02LogP5 = N3.frac (2260210633589740515054545363329221448257081085199453603966813039325721497929673936422292915358958268837813352971201) (704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649) := rfl
  have hBridge3 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hInt4 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge8 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge10 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge9.trans hBridge8
  have hInt11 : (704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2260210633589740515054545363329221448257081085199453603966813039325721497929673936422292915358958268837813352971201 : Int) * (74272797628091009743041 : Int) * (2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721 : Int) = (167872166985470157640660273239785978130810927187298106370475066598681539423820415397347609288636748327378983473590515976069455636883162241 : Int) * 704164482274377018494884507420449992394423997687734214693189529221010078746444784983941750534141895441315565072203287411649 * 3711374873032905382312129 := rfl
  have hBridge15 : (q11EdgeS000G019082F02LogP5 * (q11EdgeS000G019082F02LogY ^ 2)) = N3.frac (167872166985470157640660273239785978130810927187298106370475066598681539423820415397347609288636748327378983473590515976069455636883162241) (2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167872166985470157640660273239785978130810927187298106370475066598681539423820415397347609288636748327378983473590515976069455636883162241 : Int) * 2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721 = (167872166985470157640660273239785978130810927187298106370475066598681539423820415397347609288636748327378983473590515976069455636883162241 : Int) * 2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721 := rfl
  have hBridge19 : (q11EdgeS000G019082F02LogP5 * (q11EdgeS000G019082F02LogY ^ 2)) = q11EdgeS000G019082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02LogY ^ 2) 5 q11EdgeS000G019082F02LogP5 q11EdgeS000G019082F02LogP6 q11EdgeS000G019082F02LogP5_exact hBridge19
def q11EdgeS000G019082F02LogPositive : QI := ⟨((437179094331 : Rat) / 137438953472), ((3497432754691 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F02LogPositive_exact : logPos q11EdgeS000G019082F02LogArgument q11EdgeS000G019082F02LogK = q11EdgeS000G019082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082F02LogArgument q11EdgeS000G019082F02LogK q11EdgeS000G019082F02LogDown q11EdgeS000G019082F02LogUp q11EdgeS000G019082F02LogY q11EdgeS000G019082F02LogH0 q11EdgeS000G019082F02LogP6 q11EdgeS000G019082F02LogPositive
    q11EdgeS000G019082F02LogDown_exact q11EdgeS000G019082F02LogUp_exact q11EdgeS000G019082F02LogY_exact q11EdgeS000G019082F02LogH0_exact q11EdgeS000G019082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F02LogDown = N3.frac (826981266847) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082F02LogUp = N3.frac (25843164589) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G019082F02LogY = N3.frac (-272530360929) (1926492894623) := rfl
  have hBridge7 : q11EdgeS000G019082F02LogH0 = N3.frac (272933814244712744326494090964281536150288909195559641878136405165422085961759327599955411338315253533566550133980032760290828) (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865) := rfl
  have hBridge8 : q11EdgeS000G019082F02LogP6 = N3.frac (167872166985470157640660273239785978130810927187298106370475066598681539423820415397347609288636748327378983473590515976069455636883162241) (2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826981266847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826981266846 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926492894623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926492894622 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272530360929 : Int) * 1 < (0 : Int) * 1926492894623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272530360928 rfl
  have hBridge16 : q11EdgeS000G019082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082F02LogY) = N3.frac (272530360929) (1926492894623) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272530360929) (1926492894623))
  have hInt18 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272530360929 : Int) * (272933814244712744326494090964281536150288909195559641878136405165422085961759327599955411338315253533566550133980032760290828 : Int) * (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 : Int) = (-74382750905840205741225531627681404694208797610691576245194497933627061037786333642648199576337714972289034524654951635441303493848259212 : Int) * 1926492894623 * 271103325675635152120530535356873247071853239109777672656877968750088880317381242218817573955644629744906492552798265653484865 := rfl
  have hBridge22 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0) = N3.frac (-74382750905840205741225531627681404694208797610691576245194497933627061037786333642648199576337714972289034524654951635441303493848259212) (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74382750905840205741225531627681404694208797610691576245194497933627061037786333642648199576337714972289034524654951635441303493848259212 : Int) * (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 : Int) = (-148765501811680411482451063255362809388417595221383152490388995867254122075572667285296399152675429944578069049309903270882606987696518424 : Int) * 1 * 522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) = N3.frac (-148765501811680411482451063255362809388417595221383152490388995867254122075572667285296399152675429944578069049309903270882606987696518424) (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5034731912767287952780428604017914874920547175005375074263246256602954107739467581562053060649665441404730908780587053759343955274578341925992948181600848593183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272530360929 : Int) * (167872166985470157640660273239785978130810927187298106370475066598681539423820415397347609288636748327378983473590515976069455636883162241 : Int) * (5034731912767287952780428604017914874920547175005375074263246256602954107739467581562053060649665441404730908780587053759343955274578341925992948181600848593183 : Int) = (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889 : Int) * 1926492894623 * 2613418365995347559670431400170654412294047878354740116704652202000780276894694566704515623088902090816819232036943434581040398859934841491428590721 := rfl
  have hBridge32 : ((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) = N3.frac (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889) (5034731912767287952780428604017914874920547175005375074263246256602954107739467581562053060649665441404730908780587053759343955274578341925992948181600848593183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926492894623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272530360929 : Int) * (-272530360929 : Int) * (3711374873032905382312129 : Int) = (74272797628091009743041 : Int) * 1926492894623 * 1926492894623 := rfl
  have hBridge37 : (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) = N3.frac (74272797628091009743041) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082F02LogY ^ 2) = (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogY) := pow_two q11EdgeS000G019082F02LogY
  have hBridge39 : (q11EdgeS000G019082F02LogY ^ 2) = N3.frac (74272797628091009743041) (3711374873032905382312129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711374873032905382312129 - (74272797628091009743041 : Int) * 1) * (3711374873032905382312129 : Int) = (3637102075404814372569088 : Int) * 1 * 3711374873032905382312129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2)) = N3.frac (3637102075404814372569088) (3711374873032905382312129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5034731912767287952780428604017914874920547175005375074263246256602954107739467581562053060649665441404730908780587053759343955274578341925992948181600848593183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711374873032905382312129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4933975821760217937641577615345420645485796746353263704782630270389630241961644447126337093780427013429797593299933708169592475306336402041975349678709487435776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637102075404814372569088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889 : Int) * 3711374873032905382312129 * (4933975821760217937641577615345420645485796746353263704782630270389630241961644447126337093780427013429797593299933708169592475306336402041975349678709487435776 : Int) = (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889 : Int) * 5034731912767287952780428604017914874920547175005375074263246256602954107739467581562053060649665441404730908780587053759343955274578341925992948181600848593183 * (3637102075404814372569088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))) = N3.frac (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889) (4933975821760217937641577615345420645485796746353263704782630270389630241961644447126337093780427013429797593299933708169592475306336402041975349678709487435776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4933975821760217937641577615345420645485796746353263704782630270389630241961644447126337093780427013429797593299933708169592475306336402041975349678709487435776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889 : Int) * (2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888 : Int) = (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889 : Int) * 1 * 4933975821760217937641577615345420645485796746353263704782630270389630241961644447126337093780427013429797593299933708169592475306336402041975349678709487435776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2)))) = N3.frac (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889) (2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G019082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G019082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G019082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25843164589 : Int) * 1099511627776 - (826981266847 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G019082F02LogUp - q11EdgeS000G019082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826981266847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826981266847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826981266847 : Int) = (1 : Int) * 1099511627776 * (826981266847 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082F02LogUp - q11EdgeS000G019082F02LogDown) / q11EdgeS000G019082F02LogDown) = N3.frac (1) (826981266847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-148765501811680411482451063255362809388417595221383152490388995867254122075572667285296399152675429944578069049309903270882606987696518424 : Int) * 2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888 - (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889 : Int) * 522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895) * (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) = (-270537657711564599527264921977824517023795692894740048885980148660723536992159697383447876405417249764776578410903133300194041862264811194661218220411011877965921 : Int) * 522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 * 2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) = N3.frac (-270537657711564599527264921977824517023795692894740048885980148660723536992159697383447876405417249764776578410903133300194041862264811194661218220411011877965921) (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-270537657711564599527264921977824517023795692894740048885980148660723536992159697383447876405417249764776578410903133300194041862264811194661218220411011877965921 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880) * (18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 : Int) = (57624527806755417468780281508783821097365263189965636871131482943293285183172155779849550523230422451130534146248191729551098861510503589428355138777397751534055718498050713571 : Int) * 949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) + ((q11EdgeS000G019082F02LogK : Rat) * L2.lo)) = N3.frac (57624527806755417468780281508783821097365263189965636871131482943293285183172155779849550523230422451130534146248191729551098861510503589428355138777397751534055718498050713571) (18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-148765501811680411482451063255362809388417595221383152490388995867254122075572667285296399152675429944578069049309903270882606987696518424 : Int) * 2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888 + (45750262258483539960567671351910632782703202761811491713463804089333992334703120508317852908707445960033531418626749458509549471492321770142594481889 : Int) * 522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895) * (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) = (-270537657676336897588232596208187410082824505652058582759385300041356407843372523285726473614012503025071845021677314107851444779212458101612130457401214126911391 : Int) * 522278630622776241392731807646122588069963605481634140258724997087435264331156800261173363210192198967189994928506523457356178261170380895 * 2466987910880108968820788807672710322742898373176631852391315135194815120980822223563168546890213506714898796649966854084796237653168201020987674839354743717888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) = N3.frac (-270537657676336897588232596208187410082824505652058582759385300041356407843372523285726473614012503025071845021677314107851444779212458101612130457401214126911391) (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826981266847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-270537657676336897588232596208187410082824505652058582759385300041356407843372523285726473614012503025071845021677314107851444779212458101612130457401214126911391 : Int) * 826981266847 + (1 : Int) * 949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880) * (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) = (-270537657675188394733615258316599526764583707312491287555312921181299677812704629672762923523275994172041903226636850233170437994509993263849430715895735363432351 : Int) * 949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 * 826981266847 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) + ((q11EdgeS000G019082F02LogUp - q11EdgeS000G019082F02LogDown) / q11EdgeS000G019082F02LogDown)) = N3.frac (-270537657675188394733615258316599526764583707312491287555312921181299677812704629672762923523275994172041903226636850233170437994509993263849430715895735363432351) (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-270537657675188394733615258316599526764583707312491287555312921181299677812704629672762923523275994172041903226636850233170437994509993263849430715895735363432351 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880) * (18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 : Int) = (57624527807449238513671612521312606803393095298215658399412643428518750490318387418680402497527551860407377687146132252077835770448072332655837367285348063223412928162696058909 : Int) * 949790345688841952996003690953993474256015873673003263170656327050003821577616556071819890552732200085236036710237238822646551496469757393080254813151576331386880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) + ((q11EdgeS000G019082F02LogUp - q11EdgeS000G019082F02LogDown) / q11EdgeS000G019082F02LogDown)) + ((q11EdgeS000G019082F02LogK : Rat) * L2.hi)) = N3.frac (57624527807449238513671612521312606803393095298215658399412643428518750490318387418680402497527551860407377687146132252077835770448072332655837367285348063223412928162696058909) (18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497432754648 : Int) * 18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 ≤ (57624527806755417468780281508783821097365263189965636871131482943293285183172155779849550523230422451130534146248191729551098861510503589428355138777397751534055718498050713571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10961586316152722760493238837050968243033998505301367912469827875380964592881876489854873618364428092605624092395307819510924121599983052386721215313827940072973961448543748096 rfl
  have hInt115 : (57624527806755417468780281508783821097365263189965636871131482943293285183172155779849550523230422451130534146248191729551098861510503589428355138777397751534055718498050713571 : Int) * 1099511627776 < ((3497432754648 : Int)+1) * 18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7154226856928521765339961445122064026558589417233636954524196917290311911207794760904630519680543375084577413460962757398075349997111624452730666345709877527026038551456251903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) + ((q11EdgeS000G019082F02LogK : Rat) * L2.lo))) = N3.frac (3497432754648) 1099511627776 := root129_rdn_cert (3497432754648 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497432754691 : Int)-1) * 18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 < (57624527807449238513671612521312606803393095298215658399412643428518750490318387418680402497527551860407377687146132252077835770448072332655837367285348063223412928162696058909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12961739500452983292254248677126709422564315106293148003262144810556305896377867746295770098579183125583373455836438816977837940469567550018181148504945654368496691774576656383 rfl
  have hInt119 : (57624527807449238513671612521312606803393095298215658399412643428518750490318387418680402497527551860407377687146132252077835770448072332655837367285348063223412928162696058909 : Int) * 1099511627776 ≤ (3497432754691 : Int) * 18115813173081244525833200282173032269592587922535004866994024792671276504089671250759504138044971467690201505856270576908999471597094676839451881659537817600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5154073672628261233578951605046322847028272816241856863731879982114970607711803504463734039465788342106828050019831759931161531127527126821270733154592163231503308225423343616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) + ((q11EdgeS000G019082F02LogUp - q11EdgeS000G019082F02LogDown) / q11EdgeS000G019082F02LogDown)) + ((q11EdgeS000G019082F02LogK : Rat) * L2.hi))) = N3.frac (3497432754691) 1099511627776 := root129_rup_cert (3497432754691 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082F02LogPositive.lo = N3.frac (437179094331) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G019082F02LogPositive.hi = N3.frac (3497432754691) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497432754648 : Int) * 137438953472 = (437179094331 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) + ((q11EdgeS000G019082F02LogK : Rat) * L2.lo))) = q11EdgeS000G019082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497432754691 : Int) * 1099511627776 = (3497432754691 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082F02LogY * q11EdgeS000G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082F02LogY) * q11EdgeS000G019082F02LogP6) / ((1 : Rat) - (q11EdgeS000G019082F02LogY ^ 2))))) + ((q11EdgeS000G019082F02LogUp - q11EdgeS000G019082F02LogDown) / q11EdgeS000G019082F02LogDown)) + ((q11EdgeS000G019082F02LogK : Rat) * L2.hi))) = q11EdgeS000G019082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082F02LogValue : QI := ⟨((437179094331 : Rat) / 137438953472), ((3497432754691 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F02LogValue_exact : logI q11EdgeS000G019082F02LogArgument = q11EdgeS000G019082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082F02LogArgument q11EdgeS000G019082F02LogK q11EdgeS000G019082F02LogPositive q11EdgeS000G019082F02LogValue q11EdgeS000G019082F02LogK_exact q11EdgeS000G019082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F02LogArgument = N3.frac (2351473939465557613208325275695647449794601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (2351473939465557613208325275695647449794601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2351473939465557613208325275695647449794600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F02LogPositive.lo = N3.frac (437179094331) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G019082F02LogPositive.hi = N3.frac (3497432754691) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082F02LogValue.lo = N3.frac (437179094331) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G019082F02LogValue.hi = N3.frac (3497432754691) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (437179094331 : Int) * 137438953472 = (437179094331 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G019082F02LogPositive.lo = q11EdgeS000G019082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497432754691 : Int) * 1099511627776 = (3497432754691 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082F02LogPositive.hi = q11EdgeS000G019082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082F02AtanMagnitude : Rat := ((1533414283808797252301 : Rat) / 10703909412500000000)
def q11EdgeS000G019082F02AtanReduced : Rat := ((10703909412500000000 : Rat) / 1533414283808797252301)
def q11EdgeS000G019082F02AtanRatio : Rat := ((10703909412500000000 : Rat) / 1533414283808797252301)
def q11EdgeS000G019082F02AtanDown : Rat := ((479692319 : Rat) / 68719476736)
def q11EdgeS000G019082F02AtanUp : Rat := ((7675077105 : Rat) / 1099511627776)
def q11EdgeS000G019082F02AtanIndex : Nat := 0
theorem q11EdgeS000G019082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082F02AtanArgument = q11EdgeS000G019082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082F02AtanArgument = N3.frac (1533414283808797252301) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (1533414283808797252301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533414283808797252301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082F02AtanMagnitude = N3.frac (1533414283808797252301) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1533414283808797252301 : Int) * 10703909412500000000 = (1533414283808797252301 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082F02AtanArgument = q11EdgeS000G019082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082F02AtanMagnitude = q11EdgeS000G019082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G019082F02AtanMagnitude = N3.frac (1533414283808797252301) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (1533414283808797252301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522710374396297252300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (1533414283808797252301 : Int) = (10703909412500000000 : Int) * 1 * (1533414283808797252301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082F02AtanMagnitude) = N3.frac (10703909412500000000) (1533414283808797252301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082F02AtanReduced = N3.frac (10703909412500000000) (1533414283808797252301) := rfl
  have hInt14 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 1533414283808797252301 = (10703909412500000000 : Int) * 1533414283808797252301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082F02AtanMagnitude) = q11EdgeS000G019082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082F02AtanIndex_exact : atIdx q11EdgeS000G019082F02AtanReduced = q11EdgeS000G019082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G019082F02AtanReduced = N3.frac (10703909412500000000) (1533414283808797252301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1533414283808797252301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533414283808797252300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 1533414283808797252301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1447783008508797252300 rfl
  have hBridge13 : q11EdgeS000G019082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082F02AtanIndex]
theorem q11EdgeS000G019082F02AtanRatio_exact : (q11EdgeS000G019082F02AtanReduced - (q11EdgeS000G019082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082F02AtanReduced * ((q11EdgeS000G019082F02AtanIndex : Rat) / 4)) = q11EdgeS000G019082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G019082F02AtanReduced = N3.frac (10703909412500000000) (1533414283808797252301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 1533414283808797252301) * (1533414283808797252301 : Int) = (10703909412500000000 : Int) * 1533414283808797252301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082F02AtanReduced - ((q11EdgeS000G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (1533414283808797252301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1533414283808797252301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082F02AtanReduced * ((q11EdgeS000G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082F02AtanReduced * ((q11EdgeS000G019082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (1533414283808797252301 : Int) = (10703909412500000000 : Int) * 1533414283808797252301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F02AtanReduced - ((q11EdgeS000G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F02AtanReduced * ((q11EdgeS000G019082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (1533414283808797252301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082F02AtanRatio = N3.frac (10703909412500000000) (1533414283808797252301) := rfl
  have hInt35 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1533414283808797252301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 1533414283808797252301 = (10703909412500000000 : Int) * 1533414283808797252301 := rfl
  have hBridge38 : ((q11EdgeS000G019082F02AtanReduced - ((q11EdgeS000G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F02AtanReduced * ((q11EdgeS000G019082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082F02AtanDown_exact : rdn q11EdgeS000G019082F02AtanRatio = q11EdgeS000G019082F02AtanDown := by
  have hBridge1 : q11EdgeS000G019082F02AtanRatio = N3.frac (10703909412500000000) (1533414283808797252301) := rfl
  have hInt2 : 0 < (1533414283808797252301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7675077104 : Int) * 1533414283808797252301 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097265136686483583696 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((7675077104 : Int)+1) * 1533414283808797252301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436149147122313668604 rfl
  have hBridge5 : (rdn q11EdgeS000G019082F02AtanRatio) = N3.frac (7675077104) 1099511627776 := root129_rdn_cert (7675077104 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7675077104 : Int) * 68719476736 = (479692319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082F02AtanRatio) = q11EdgeS000G019082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082F02AtanUp_exact : rup q11EdgeS000G019082F02AtanRatio = q11EdgeS000G019082F02AtanUp := by
  have hBridge1 : q11EdgeS000G019082F02AtanRatio = N3.frac (10703909412500000000) (1533414283808797252301) := rfl
  have hInt2 : 0 < (1533414283808797252301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7675077105 : Int)-1) * 1533414283808797252301 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097265136686483583695 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (7675077105 : Int) * 1533414283808797252301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436149147122313668605 rfl
  have hBridge5 : (rup q11EdgeS000G019082F02AtanRatio) = N3.frac (7675077105) 1099511627776 := root129_rup_cert (7675077105 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F02AtanUp = N3.frac (7675077105) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7675077105 : Int) * 1099511627776 = (7675077105 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082F02AtanRatio) = q11EdgeS000G019082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082F02AtanH0 : Rat := ((8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS000G019082F02AtanH1 : Rat := ((574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS000G019082F02AtanH2 : Rat := ((72978878126730750829889883973987172108881301937938970104856837939973 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G019082F02AtanH3 : Rat := ((2207690106801006757042608921928045558819119295 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G019082F02AtanH4 : Rat := ((51943960369077928970807 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G019082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F02AtanP1 : Rat := ((230104720907597761 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G019082F02AtanP2 : Rat := ((52948182583963458158797535772213121 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G019082F02AtanP3 : Rat := ((12183626776047439992086251636296909907209154634422081 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G019082F02AtanP4 : Rat := ((2803510038944731268896114115218981995049250271592141815226574244560641 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G019082F02AtanP5 : Rat := ((645100895073025918391845949967313703229093203360646377818672419797952312389024200324801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G019082F02AtanP6 : Rat := ((148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G019082F02AtanH6_exact : hsum (-q11EdgeS000G019082F02AtanDown ^ 2) 6 0 = q11EdgeS000G019082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge8 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (-230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082F02AtanH5_exact : hsum (-q11EdgeS000G019082F02AtanDown ^ 2) 5 1 = q11EdgeS000G019082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge8 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (-230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-230104720907597761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH6)) = q11EdgeS000G019082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F02AtanDown ^ 2) 5 0 q11EdgeS000G019082F02AtanH6 q11EdgeS000G019082F02AtanH5 q11EdgeS000G019082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2fce7d8717fa97ed : q11EdgeS000G019082F02AtanH4 = N3.frac (51943960369077928970807) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanH4_exact : hsum (-q11EdgeS000G019082F02AtanDown ^ 2) 4 2 = q11EdgeS000G019082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge8 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (-230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F02AtanH4 = N3.frac (51943960369077928970807) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2fce7d8717fa97ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-230104720907597761 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-230104720907597761 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH5) = N3.frac (-230104720907597761) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-230104720907597761 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51943960369077928970807 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH5)) = N3.frac (51943960369077928970807) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51943960369077928970807 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51943960369077928970807 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH5)) = q11EdgeS000G019082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F02AtanDown ^ 2) 4 1 q11EdgeS000G019082F02AtanH5 q11EdgeS000G019082F02AtanH4 q11EdgeS000G019082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ce52d0920dbb0098 : q11EdgeS000G019082F02AtanH3 = N3.frac (2207690106801006757042608921928045558819119295) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanH3_exact : hsum (-q11EdgeS000G019082F02AtanDown ^ 2) 3 3 = q11EdgeS000G019082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge8 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (-230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F02AtanH3 = N3.frac (2207690106801006757042608921928045558819119295) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ce52d0920dbb0098
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F02AtanH4 = N3.frac (51943960369077928970807) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2fce7d8717fa97ed
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-230104720907597761 : Int) * (51943960369077928970807 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-11952550503561995632455294877461467563127 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH4) = N3.frac (-11952550503561995632455294877461467563127) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-11952550503561995632455294877461467563127 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207690106801006757042608921928045558819119295 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH4)) = N3.frac (2207690106801006757042608921928045558819119295) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207690106801006757042608921928045558819119295 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207690106801006757042608921928045558819119295 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH4)) = q11EdgeS000G019082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F02AtanDown ^ 2) 3 2 q11EdgeS000G019082F02AtanH4 q11EdgeS000G019082F02AtanH3 q11EdgeS000G019082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f661839e29b21a6c : q11EdgeS000G019082F02AtanH2 = N3.frac (72978878126730750829889883973987172108881301937938970104856837939973) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanH2_exact : hsum (-q11EdgeS000G019082F02AtanDown ^ 2) 2 4 = q11EdgeS000G019082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge8 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (-230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F02AtanH2 = N3.frac (72978878126730750829889883973987172108881301937938970104856837939973) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f661839e29b21a6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F02AtanH3 = N3.frac (2207690106801006757042608921928045558819119295) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ce52d0920dbb0098
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-230104720907597761 : Int) * (2207690106801006757042608921928045558819119295 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-507999915875910353461842159287497622599834928312798876133898495 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH3) = N3.frac (-507999915875910353461842159287497622599834928312798876133898495) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-507999915875910353461842159287497622599834928312798876133898495 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72978878126730750829889883973987172108881301937938970104856837939973 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH3)) = N3.frac (72978878126730750829889883973987172108881301937938970104856837939973) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72978878126730750829889883973987172108881301937938970104856837939973 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72978878126730750829889883973987172108881301937938970104856837939973 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH3)) = q11EdgeS000G019082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F02AtanDown ^ 2) 2 3 q11EdgeS000G019082F02AtanH3 q11EdgeS000G019082F02AtanH2 q11EdgeS000G019082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a9b8927ab6422600 : q11EdgeS000G019082F02AtanH1 = N3.frac (574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanH1_exact : hsum (-q11EdgeS000G019082F02AtanDown ^ 2) 1 5 = q11EdgeS000G019082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge8 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (-230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F02AtanH1 = N3.frac (574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a9b8927ab6422600
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F02AtanH2 = N3.frac (72978878126730750829889883973987172108881301937938970104856837939973) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f661839e29b21a6c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-230104720907597761 : Int) * (72978878126730750829889883973987172108881301937938970104856837939973 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-16792784383500970323214283085723756093046481144407221946704823556076865312419347200453 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH2) = N3.frac (-16792784383500970323214283085723756093046481144407221946704823556076865312419347200453) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-16792784383500970323214283085723756093046481144407221946704823556076865312419347200453 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH2)) = N3.frac (574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH2)) = q11EdgeS000G019082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F02AtanDown ^ 2) 1 4 q11EdgeS000G019082F02AtanH2 q11EdgeS000G019082F02AtanH1 q11EdgeS000G019082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e90d27ecd8b678c1 : q11EdgeS000G019082F02AtanH0 = N3.frac (8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanH0_exact : hsum (-q11EdgeS000G019082F02AtanDown ^ 2) 0 6 = q11EdgeS000G019082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge8 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (-230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F02AtanH0 = N3.frac (8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e90d27ecd8b678c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F02AtanH1 = N3.frac (574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a9b8927ab6422600
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-230104720907597761 : Int) * (574391545268920070719143282326492346559933807689792206421789188488043142184163629393479227 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-132170206215788657998610662692274572865031856758425458684327992219734079665962091493521867049806974425210747 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH1) = N3.frac (-132170206215788657998610662692274572865031856758425458684327992219734079665962091493521867049806974425210747) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-132170206215788657998610662692274572865031856758425458684327992219734079665962091493521867049806974425210747 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH1)) = N3.frac (8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F02AtanDown ^ 2)) * q11EdgeS000G019082F02AtanH1)) = q11EdgeS000G019082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F02AtanDown ^ 2) 0 5 q11EdgeS000G019082F02AtanH1 q11EdgeS000G019082F02AtanH0 q11EdgeS000G019082F02AtanH1_exact hBridge33
theorem q11EdgeS000G019082F02AtanP0_exact : (q11EdgeS000G019082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e3fa9955aac33bb1 : q11EdgeS000G019082F02AtanP1 = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanP1_exact : (q11EdgeS000G019082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G019082F02AtanP1 = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e3fa9955aac33bb1
  have hBridge2 : q11EdgeS000G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge10 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (230104720907597761 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F02AtanP0 * (q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230104720907597761 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (230104720907597761 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F02AtanP0 * (q11EdgeS000G019082F02AtanDown ^ 2)) = q11EdgeS000G019082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02AtanDown ^ 2) 0 q11EdgeS000G019082F02AtanP0 q11EdgeS000G019082F02AtanP1 q11EdgeS000G019082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_64ebad57cf247639 : q11EdgeS000G019082F02AtanP2 = N3.frac (52948182583963458158797535772213121) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanP2_exact : (q11EdgeS000G019082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G019082F02AtanP2 = N3.frac (52948182583963458158797535772213121) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_64ebad57cf247639
  have hBridge2 : q11EdgeS000G019082F02AtanP1 = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e3fa9955aac33bb1
  have hBridge3 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge10 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230104720907597761 : Int) * (230104720907597761 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (52948182583963458158797535772213121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F02AtanP1 * (q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (52948182583963458158797535772213121) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52948182583963458158797535772213121 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (52948182583963458158797535772213121 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F02AtanP1 * (q11EdgeS000G019082F02AtanDown ^ 2)) = q11EdgeS000G019082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02AtanDown ^ 2) 1 q11EdgeS000G019082F02AtanP1 q11EdgeS000G019082F02AtanP2 q11EdgeS000G019082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e16b795182b414f : q11EdgeS000G019082F02AtanP3 = N3.frac (12183626776047439992086251636296909907209154634422081) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanP3_exact : (q11EdgeS000G019082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G019082F02AtanP3 = N3.frac (12183626776047439992086251636296909907209154634422081) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0e16b795182b414f
  have hBridge2 : q11EdgeS000G019082F02AtanP2 = N3.frac (52948182583963458158797535772213121) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_64ebad57cf247639
  have hBridge3 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge10 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52948182583963458158797535772213121 : Int) * (230104720907597761 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (12183626776047439992086251636296909907209154634422081 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F02AtanP2 * (q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (12183626776047439992086251636296909907209154634422081) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12183626776047439992086251636296909907209154634422081 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (12183626776047439992086251636296909907209154634422081 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F02AtanP2 * (q11EdgeS000G019082F02AtanDown ^ 2)) = q11EdgeS000G019082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02AtanDown ^ 2) 2 q11EdgeS000G019082F02AtanP2 q11EdgeS000G019082F02AtanP3 q11EdgeS000G019082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b7259f8c3aa8e797 : q11EdgeS000G019082F02AtanP4 = N3.frac (2803510038944731268896114115218981995049250271592141815226574244560641) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanP4_exact : (q11EdgeS000G019082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G019082F02AtanP4 = N3.frac (2803510038944731268896114115218981995049250271592141815226574244560641) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b7259f8c3aa8e797
  have hBridge2 : q11EdgeS000G019082F02AtanP3 = N3.frac (12183626776047439992086251636296909907209154634422081) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0e16b795182b414f
  have hBridge3 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge10 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12183626776047439992086251636296909907209154634422081 : Int) * (230104720907597761 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (2803510038944731268896114115218981995049250271592141815226574244560641 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F02AtanP3 * (q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (2803510038944731268896114115218981995049250271592141815226574244560641) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2803510038944731268896114115218981995049250271592141815226574244560641 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (2803510038944731268896114115218981995049250271592141815226574244560641 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F02AtanP3 * (q11EdgeS000G019082F02AtanDown ^ 2)) = q11EdgeS000G019082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02AtanDown ^ 2) 3 q11EdgeS000G019082F02AtanP3 q11EdgeS000G019082F02AtanP4 q11EdgeS000G019082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8829a1a5b454e532 : q11EdgeS000G019082F02AtanP5 = N3.frac (645100895073025918391845949967313703229093203360646377818672419797952312389024200324801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanP5_exact : (q11EdgeS000G019082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G019082F02AtanP5 = N3.frac (645100895073025918391845949967313703229093203360646377818672419797952312389024200324801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8829a1a5b454e532
  have hBridge2 : q11EdgeS000G019082F02AtanP4 = N3.frac (2803510038944731268896114115218981995049250271592141815226574244560641) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b7259f8c3aa8e797
  have hBridge3 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge10 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2803510038944731268896114115218981995049250271592141815226574244560641 : Int) * (230104720907597761 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (645100895073025918391845949967313703229093203360646377818672419797952312389024200324801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F02AtanP4 * (q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (645100895073025918391845949967313703229093203360646377818672419797952312389024200324801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (645100895073025918391845949967313703229093203360646377818672419797952312389024200324801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (645100895073025918391845949967313703229093203360646377818672419797952312389024200324801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F02AtanP4 * (q11EdgeS000G019082F02AtanDown ^ 2)) = q11EdgeS000G019082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02AtanDown ^ 2) 4 q11EdgeS000G019082F02AtanP4 q11EdgeS000G019082F02AtanP5 q11EdgeS000G019082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1948306ea26968ec : q11EdgeS000G019082F02AtanP6 = N3.frac (148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanP6_exact : (q11EdgeS000G019082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G019082F02AtanP6 = N3.frac (148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_1948306ea26968ec
  have hBridge2 : q11EdgeS000G019082F02AtanP5 = N3.frac (645100895073025918391845949967313703229093203360646377818672419797952312389024200324801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8829a1a5b454e532
  have hBridge3 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (479692319 : Int) * (479692319 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (230104720907597761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F02AtanDown ^ 2) = (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanDown) := pow_two q11EdgeS000G019082F02AtanDown
  have hBridge10 : (q11EdgeS000G019082F02AtanDown ^ 2) = N3.frac (230104720907597761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (645100895073025918391845949967313703229093203360646377818672419797952312389024200324801 : Int) * (230104720907597761 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F02AtanP5 * (q11EdgeS000G019082F02AtanDown ^ 2)) = N3.frac (148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F02AtanP5 * (q11EdgeS000G019082F02AtanDown ^ 2)) = q11EdgeS000G019082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F02AtanDown ^ 2) 5 q11EdgeS000G019082F02AtanP5 q11EdgeS000G019082F02AtanP6 q11EdgeS000G019082F02AtanP5_exact hBridge19
def q11EdgeS000G019082F02AtanSeries : QI := ⟨((239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Rat) / (45045 * 2 ^ 468)), ((239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G019082F02AtanShifted : QI := ⟨((239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Rat) / (45045 * 2 ^ 468)), ((239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G019082F02AtanPositive : QI := ⟨((1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517 : Rat) / (859165191650390625 * 2 ^ 468)), ((1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G019082F02AtanValue : QI := ⟨((859716936865 : Rat) / 549755813888), ((429858468433 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ed549cf085eb034a : q11EdgeS000G019082F02AtanSeries.lo = N3.frac (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c60f890e90101f3f : q11EdgeS000G019082F02AtanSeries.hi = N3.frac (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanSeries_exact : atser q11EdgeS000G019082F02AtanRatio = q11EdgeS000G019082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082F02AtanRatio q11EdgeS000G019082F02AtanDown q11EdgeS000G019082F02AtanUp q11EdgeS000G019082F02AtanH0 q11EdgeS000G019082F02AtanP6 q11EdgeS000G019082F02AtanSeries
    q11EdgeS000G019082F02AtanDown_exact q11EdgeS000G019082F02AtanUp_exact q11EdgeS000G019082F02AtanH0_exact q11EdgeS000G019082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F02AtanDown = N3.frac (479692319) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G019082F02AtanUp = N3.frac (7675077105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082F02AtanH0 = N3.frac (8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e90d27ecd8b678c1
  have hBridge7 : q11EdgeS000G019082F02AtanP6 = N3.frac (148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_1948306ea26968ec
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (479692319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479692319 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (479692319 : Int) * (8137567879105116345979051657212360525283875000110569926542078888366884537942452294510223507536173749031229481093 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (3903528806947844904767497614868990295837480132109164544474629473041652966810858429700480083538341162059714473206667824667 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanH0) = N3.frac (3903528806947844904767497614868990295837480132109164544474629473041652966810858429700480083538341162059714473206667824667) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (479692319 : Int) * (148440761418020136491672817627770833680945527648548055217420155950317425616702535798013168350324860370561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (71205893078735807662387058077129470008976066270410633590184323805149414680186044530129452318504736674505605420959 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanP6) = N3.frac (71205893078735807662387058077129470008976066270410633590184323805149414680186044530129452318504736674505605420959) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71205893078735807662387058077129470008976066270410633590184323805149414680186044530129452318504736674505605420959 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (71205893078735807662387058077129470008976066270410633590184323805149414680186044530129452318504736674505605420959 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanP6) / (13 : Rat)) = N3.frac (71205893078735807662387058077129470008976066270410633590184323805149414680186044530129452318504736674505605420959) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((3903528806947844904767497614868990295837480132109164544474629473041652966810858429700480083538341162059714473206667824667 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (71205893078735807662387058077129470008976066270410633590184323805149414680186044530129452318504736674505605420959 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanH0) - ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanP6) / (13 : Rat))) = N3.frac (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((3903528806947844904767497614868990295837480132109164544474629473041652966810858429700480083538341162059714473206667824667 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (71205893078735807662387058077129470008976066270410633590184323805149414680186044530129452318504736674505605420959 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (239640616837006276370637122512399397265232791235218777859365837627533642285176243207436705651604012261329482748751523494456966714393991559132951 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanH0) + ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanP6) / (13 : Rat))) = N3.frac (239640616837006276370637122512399397265232791235218777859365837627533642285176243207436705651604012261329482748751523494456966714393991559132951) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7675077105 : Int) * 68719476736 - (479692319 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G019082F02AtanUp - q11EdgeS000G019082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((239640616837006276370637122512399397265232791235218777859365837627533642285176243207436705651604012261329482748751523494456966714393991559132951 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanH0) + ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F02AtanUp - q11EdgeS000G019082F02AtanDown)) = N3.frac (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082F02AtanSeries.lo = N3.frac (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ed549cf085eb034a
  have hBridge52 : q11EdgeS000G019082F02AtanSeries.hi = N3.frac (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c60f890e90101f3f
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanH0) - ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanP6) / (13 : Rat))) = q11EdgeS000G019082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanH0) + ((q11EdgeS000G019082F02AtanDown * q11EdgeS000G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F02AtanUp - q11EdgeS000G019082F02AtanDown)) = q11EdgeS000G019082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b6c44adf696c9166 : q11EdgeS000G019082F02AtanShifted.lo = N3.frac (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_050406eade20c0ae : q11EdgeS000G019082F02AtanShifted.hi = N3.frac (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanShifted_exact : atanS q11EdgeS000G019082F02AtanReduced = q11EdgeS000G019082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082F02AtanReduced q11EdgeS000G019082F02AtanRatio q11EdgeS000G019082F02AtanIndex q11EdgeS000G019082F02AtanSeries q11EdgeS000G019082F02AtanShifted
    q11EdgeS000G019082F02AtanIndex_exact q11EdgeS000G019082F02AtanRatio_exact q11EdgeS000G019082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F02AtanSeries.lo = N3.frac (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ed549cf085eb034a
  have hBridge5 : q11EdgeS000G019082F02AtanSeries.hi = N3.frac (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c60f890e90101f3f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082F02AtanSeries.lo) = N3.frac (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082F02AtanSeries.hi) = N3.frac (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082F02AtanShifted.lo = N3.frac (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b6c44adf696c9166
  have hBridge17 : q11EdgeS000G019082F02AtanShifted.hi = N3.frac (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_050406eade20c0ae
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082F02AtanSeries.lo) = q11EdgeS000G019082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082F02AtanSeries.hi) = q11EdgeS000G019082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_992503438b14aab0 : q11EdgeS000G019082F02AtanPositive.lo = N3.frac (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_475b8f7cfc8812e8 : q11EdgeS000G019082F02AtanPositive.hi = N3.frac (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F02AtanPositive_exact : atanP q11EdgeS000G019082F02AtanMagnitude = q11EdgeS000G019082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082F02AtanMagnitude q11EdgeS000G019082F02AtanReduced q11EdgeS000G019082F02AtanShifted q11EdgeS000G019082F02AtanPositive
    q11EdgeS000G019082F02AtanReduced_exact q11EdgeS000G019082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F02AtanMagnitude = N3.frac (1533414283808797252301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (1533414283808797252301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522710374396297252300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082F02AtanShifted.lo = N3.frac (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b6c44adf696c9166
  have hBridge24 : q11EdgeS000G019082F02AtanShifted.hi = N3.frac (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_050406eade20c0ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (239640616868230002963555148849826813996414092590542354874441752034672205462372647409962807199062924042069724572600770268896072687653026793928471 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F02AtanShifted.hi) = N3.frac (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (239640616837006276370637122018942558229593644134876465384858610465329503031230552427459341681918568527640194154954418927219141560070145991887081 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F02AtanShifted.lo) = N3.frac (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082F02AtanPositive.lo = N3.frac (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_992503438b14aab0
  have hBridge46 : q11EdgeS000G019082F02AtanPositive.hi = N3.frac (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_475b8f7cfc8812e8
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F02AtanShifted.hi) = q11EdgeS000G019082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F02AtanShifted.lo) = q11EdgeS000G019082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082F02AtanValue_exact : atanI q11EdgeS000G019082F02AtanArgument = q11EdgeS000G019082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082F02AtanArgument q11EdgeS000G019082F02AtanMagnitude q11EdgeS000G019082F02AtanPositive q11EdgeS000G019082F02AtanValue
    q11EdgeS000G019082F02AtanMagnitude_exact q11EdgeS000G019082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F02AtanArgument = N3.frac (1533414283808797252301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (1533414283808797252301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533414283808797252301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F02AtanPositive.lo = N3.frac (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_992503438b14aab0
  have hBridge10 : q11EdgeS000G019082F02AtanPositive.hi = N3.frac (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_475b8f7cfc8812e8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719433873730 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153579353137882774829581780504461878872386661407852960500144475731442421411498670034095095909264977902805002075787188581670576700755617805387819506099596296192 rfl
  have hInt13 : (1024000800475211716536328915669658307709592357738734281750355802367204174180530233714915633826969742578061091830165998653492273701730629924514307329443352336517 : Int) * 1099511627776 < ((1719433873730 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 501229653580029472866304038021841406126808840435351880007450044710395513249861519090470421678764618310885953639298011118650745906463325785012180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G019082F02AtanPositive.lo) = N3.frac (1719433873730) 1099511627776 := root129_rdn_cert (1719433873730 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719433873732 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153579356737733369472108823079300573800606786119838210487248638733888120823526229435123137252175790793264749976603328838588480496295349478310464283618725330943 rfl
  have hInt17 : (1024000800475807261861886095675455591721944552342986622788724261061748542774531335265002773510903228771380405517685888138117493676678715240071451929234818148219 : Int) * 1099511627776 ≤ (1719433873732 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 501229649980178878223776995447002711198588715723366630020345881707949813837833959689442380335853805420426205738481870861732842110923594112089535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G019082F02AtanPositive.hi) = N3.frac (1719433873732) 1099511627776 := root129_rup_cert (1719433873732 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082F02AtanValue.lo = N3.frac (859716936865) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G019082F02AtanValue.hi = N3.frac (429858468433) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719433873730 : Int) * 549755813888 = (859716936865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082F02AtanPositive.lo) = q11EdgeS000G019082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719433873732 : Int) * 274877906944 = (429858468433 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082F02AtanPositive.hi) = q11EdgeS000G019082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082F02 : EV := ⟨⟨((810942172643 : Rat) / 274877906944), ((3243768690679 : Rat) / 1099511627776)⟩, ⟨((437179094331 : Rat) / 274877906944), ((3497432754691 : Rat) / 2199023255552)⟩, ⟨((859716936865 : Rat) / 549755813888), ((429858468433 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G019082F02AtU_exact : edge q11EdgeS000G019082F02U q11EdgeS000G019082Y = q11EdgeS000G019082F02 := by
  refine q11Edge082_exact q11EdgeS000G019082F02U q11EdgeS000G019082Y q11EdgeS000G019082F02LogArgument q11EdgeS000G019082F02AtanArgument q11EdgeS000G019082F02LogValue q11EdgeS000G019082F02AtanValue q11EdgeS000G019082F02
    q11EdgeS000G019082F02LogArgument_exact q11EdgeS000G019082F02AtanArgument_exact q11EdgeS000G019082F02LogValue_exact q11EdgeS000G019082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F02U = N3.frac (1533414283808797252301) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (1533414283808797252301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533414283808797252301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082F02LogValue.lo = N3.frac (437179094331) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G019082F02LogValue.hi = N3.frac (3497432754691) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (437179094331 : Int) * (274877906944 : Int) = (437179094331 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.lo) = N3.frac (437179094331) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497432754691 : Int) * (2199023255552 : Int) = (3497432754691 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.hi) = N3.frac (3497432754691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082F02AtanValue.lo = N3.frac (859716936865) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G019082F02AtanValue.hi = N3.frac (429858468433) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((437179094331 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162301187387 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.lo) - (1 : Rat)) = N3.frac (162301187387) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1533414283808797252301 : Int) * (162301187387 : Int) * (85918563721305207680039649280000 : Int) = (248874959018354002924795317927487 : Int) * 312569913953867245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.lo) - (1 : Rat))) = N3.frac (248874959018354002924795317927487) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (859716936865 : Int) * (1073982046516315096000495616 : Int) = (57514576328718385886328125 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082F02AtanValue.lo) = N3.frac (57514576328718385886328125) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((248874959018354002924795317927487 : Int) * 1073982046516315096000495616 + (57514576328718385886328125 : Int) * 85918563721305207680039649280000) * (85918563721305207680039649280000 : Int) = (253476125124651473795701567927487 : Int) * 85918563721305207680039649280000 * 1073982046516315096000495616 := rfl
  have hBridge57 : ((q11EdgeS000G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F02AtanValue.lo)) = N3.frac (253476125124651473795701567927487) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497432754691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298409499139 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298409499139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1533414283808797252301 : Int) * (1298409499139 : Int) * (687348509770441661440317194240000 : Int) = (1990999672212768837602140825268839 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.hi) - (1 : Rat))) = N3.frac (1990999672212768837602140825268839) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (429858468433 : Int) * (536991023258157548000247808 : Int) = (28757288164392642660078125 : Int) * 62513982790773449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082F02AtanValue.hi) = N3.frac (28757288164392642660078125) (536991023258157548000247808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1990999672212768837602140825268839 : Int) * 536991023258157548000247808 + (28757288164392642660078125 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (2027809001063191420207040825268839 : Int) * 687348509770441661440317194240000 * 536991023258157548000247808 := rfl
  have hBridge77 : ((q11EdgeS000G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F02AtanValue.hi)) = N3.frac (2027809001063191420207040825268839) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85918563721305207680039649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3243768690572 : Int) * 85918563721305207680039649280000 ≤ (253476125124651473795701567927487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73455802742509137838943514918912 rfl
  have hInt80 : (253476125124651473795701567927487 : Int) * 1099511627776 < ((3243768690572 : Int)+1) * 85918563721305207680039649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12462760978796069841096134361087 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F02AtanValue.lo))) = N3.frac (3243768690572) 1099511627776 := root129_rdn_cert (3243768690572 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3243768690679 : Int)-1) * 687348509770441661440317194240000 < (2027809001063191420207040825268839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274074593280011926532158404952063 rfl
  have hInt84 : (2027809001063191420207040825268839 : Int) * 1099511627776 ≤ (3243768690679 : Int) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413273916490429734908158789287936 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F02AtanValue.hi))) = N3.frac (3243768690679) 1099511627776 := root129_rup_cert (3243768690679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082F02.g.lo = N3.frac (810942172643) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3243768690572 : Int) * 274877906944 = (810942172643 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F02AtanValue.lo))) = q11EdgeS000G019082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082F02.g.hi = N3.frac (3243768690679) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3243768690679 : Int) * 1099511627776 = (3243768690679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F02AtanValue.hi))) = q11EdgeS000G019082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082F02.l.lo = N3.frac (437179094331) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (437179094331 : Int) * 274877906944 = (437179094331 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.lo) = q11EdgeS000G019082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082F02.l.hi = N3.frac (3497432754691) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497432754691 : Int) * 2199023255552 = (3497432754691 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F02LogValue.hi) = q11EdgeS000G019082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082F02.a.lo = N3.frac (859716936865) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (859716936865 : Int) * 549755813888 = (859716936865 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G019082F02AtanValue.lo = q11EdgeS000G019082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082F02.a.hi = N3.frac (429858468433) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429858468433 : Int) * 274877906944 = (429858468433 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G019082F02AtanValue.hi = q11EdgeS000G019082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082F02_exact : edge (q11EdgeS000G019082X + frequencyEdge 2) q11EdgeS000G019082Y = q11EdgeS000G019082F02 := by
  rw [q11EdgeS000G019082F02U_exact]
  exact q11EdgeS000G019082F02AtU_exact

end Li2Lean.P0.Q11Data
end
