/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G018.Coordinates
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
def q11EdgeS002G018082F00U : Rat := ((227219072997382798821 : Rat) / 78572607196634645000)
def q11EdgeS002G018082F00LogArgument : Rat := ((51811889704092452780114638108011358990041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082F00AtanArgument : Rat := ((75739690999127599607 : Rat) / 4513960693750000000)
theorem q11EdgeS002G018082F00U_exact : q11EdgeS002G018082X + frequencyEdge 0 = q11EdgeS002G018082F00U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 2 + (1 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (227219072997382798821 : Int) * 78572607196634645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G018082X + frequencyEdge 0) = N3.frac (227219072997382798821) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082F00U = N3.frac (227219072997382798821) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227219072997382798821 : Int) * 78572607196634645000 = (227219072997382798821 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X + frequencyEdge 0) = q11EdgeS002G018082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082F00LogArgument_exact : q11EdgeS002G018082F00U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082F00LogArgument := by
  have hBridge1 : q11EdgeS002G018082F00U = N3.frac (227219072997382798821) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227219072997382798821 : Int) * (227219072997382798821 : Int) * (6173654601676642407004213614276025000000 : Int) = (51628507133789972948513075608011358990041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082F00U * q11EdgeS002G018082F00U) = N3.frac (51628507133789972948513075608011358990041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00U ^ 2) = (q11EdgeS002G018082F00U * q11EdgeS002G018082F00U) := pow_two q11EdgeS002G018082F00U
  have hBridge8 : (q11EdgeS002G018082F00U ^ 2) = N3.frac (51628507133789972948513075608011358990041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((51628507133789972948513075608011358990041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (51811889704092452780114638108011358990041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082F00U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (51811889704092452780114638108011358990041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082F00LogArgument = N3.frac (51811889704092452780114638108011358990041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51811889704092452780114638108011358990041 : Int) * 6173654601676642407004213614276025000000 = (51811889704092452780114638108011358990041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082F00U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082F00AtanArgument_exact : q11EdgeS002G018082F00U / q11EdgeS002G018082Y = q11EdgeS002G018082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G018082F00U = N3.frac (227219072997382798821) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227219072997382798821 : Int) * 15714521439326929 * (4513960693750000000 : Int) = (75739690999127599607 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082F00U / q11EdgeS002G018082Y) = N3.frac (75739690999127599607) (4513960693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082F00AtanArgument = N3.frac (75739690999127599607) (4513960693750000000) := rfl
  have hInt10 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75739690999127599607 : Int) * 4513960693750000000 = (75739690999127599607 : Int) * 4513960693750000000 := rfl
  have hBridge13 : (q11EdgeS002G018082F00U / q11EdgeS002G018082Y) = q11EdgeS002G018082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082F00LogK : Int := 3
def q11EdgeS002G018082F00LogDown : Rat := ((1153445140323 : Rat) / 1099511627776)
def q11EdgeS002G018082F00LogUp : Rat := ((288361285081 : Rat) / 274877906944)
def q11EdgeS002G018082F00LogY : Rat := ((53933512547 : Rat) / 2252956768099)
theorem q11EdgeS002G018082F00LogK_exact : logRed q11EdgeS002G018082F00LogArgument = q11EdgeS002G018082F00LogK := by
  have hBridge1 : q11EdgeS002G018082F00LogArgument = N3.frac (51811889704092452780114638108011358990041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-611475287470731891051219209611320692439 : Int) * 51811889704092452780114638108011358990041 + (5131756179331390911458870869707686257753 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082F00LogArgument.num = (51811889704092452780114638108011358990041 : Int) ∧ q11EdgeS002G018082F00LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (-611475287470731891051219209611320692439) (5131756179331390911458870869707686257753) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51811889704092452780114638108011358990041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51811889704092452780114638108011358990041 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51811889704092452780114638108011358990041 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49389236813413139256033708914208200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51811889704092452780114638108011358990041 : Int) * 1 * (49389236813413139256033708914208200000000 : Int) = (51811889704092452780114638108011358990041 : Int) * 6173654601676642407004213614276025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082F00LogArgument / pow2z (3 : Int)) = N3.frac (51811889704092452780114638108011358990041) (49389236813413139256033708914208200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49389236813413139256033708914208200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49389236813413139256033708914208199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51811889704092452780114638108011358990041 : Int) * 3 ≤ (4 : Int) * 49389236813413139256033708914208200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42121278141375198683790921332798723029877 rfl
  have hBridge42 : (q11EdgeS002G018082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49389236813413139256033708914208200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49389236813413139256033708914208199999999 rfl
  have hInt45 : (2 : Int) * 49389236813413139256033708914208200000000 ≤ (51811889704092452780114638108011358990041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56657195485451079828276496495617676970123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G018082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G018082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51811889704092452780114638108011358990041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G018082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G018082F00LogDown_exact : rdn (q11EdgeS002G018082F00LogArgument / pow2z q11EdgeS002G018082F00LogK) = q11EdgeS002G018082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogArgument = N3.frac (51811889704092452780114638108011358990041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49389236813413139256033708914208200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51811889704092452780114638108011358990041 : Int) * 1 * (49389236813413139256033708914208200000000 : Int) = (51811889704092452780114638108011358990041 : Int) * 6173654601676642407004213614276025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F00LogArgument / pow2z q11EdgeS002G018082F00LogK) = N3.frac (51811889704092452780114638108011358990041) (49389236813413139256033708914208200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49389236813413139256033708914208200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1153445140323 : Int) * 49389236813413139256033708914208200000000 ≤ (51811889704092452780114638108011358990041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4071947312521147057717012000622682978816 rfl
  have hInt18 : (51811889704092452780114638108011358990041 : Int) * 1099511627776 < ((1153445140323 : Int)+1) * 49389236813413139256033708914208200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45317289500891992198316696913585517021183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082F00LogArgument / pow2z q11EdgeS002G018082F00LogK)) = N3.frac (1153445140323) 1099511627776 := root129_rdn_cert (1153445140323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F00LogDown = N3.frac (1153445140323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153445140323 : Int) * 1099511627776 = (1153445140323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082F00LogArgument / pow2z q11EdgeS002G018082F00LogK)) = q11EdgeS002G018082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F00LogUp_exact : rup (q11EdgeS002G018082F00LogArgument / pow2z q11EdgeS002G018082F00LogK) = q11EdgeS002G018082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogArgument = N3.frac (51811889704092452780114638108011358990041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49389236813413139256033708914208200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51811889704092452780114638108011358990041 : Int) * 1 * (49389236813413139256033708914208200000000 : Int) = (51811889704092452780114638108011358990041 : Int) * 6173654601676642407004213614276025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F00LogArgument / pow2z q11EdgeS002G018082F00LogK) = N3.frac (51811889704092452780114638108011358990041) (49389236813413139256033708914208200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49389236813413139256033708914208200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1153445140324 : Int)-1) * 49389236813413139256033708914208200000000 < (51811889704092452780114638108011358990041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4071947312521147057717012000622682978815 rfl
  have hInt18 : (51811889704092452780114638108011358990041 : Int) * 1099511627776 ≤ (1153445140324 : Int) * 49389236813413139256033708914208200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45317289500891992198316696913585517021184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082F00LogArgument / pow2z q11EdgeS002G018082F00LogK)) = N3.frac (1153445140324) 1099511627776 := root129_rup_cert (1153445140324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F00LogUp = N3.frac (288361285081) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153445140324 : Int) * 274877906944 = (288361285081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082F00LogArgument / pow2z q11EdgeS002G018082F00LogK)) = q11EdgeS002G018082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F00LogY_exact : logCoordinate q11EdgeS002G018082F00LogDown = q11EdgeS002G018082F00LogY := by
  have hBridge1 : q11EdgeS002G018082F00LogDown = N3.frac (1153445140323) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1153445140323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (53933512547 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082F00LogDown - (1 : Rat)) = N3.frac (53933512547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1153445140323 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2252956768099 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082F00LogDown + (1 : Rat)) = N3.frac (2252956768099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53933512547 : Int) * 1099511627776 * (2252956768099 : Int) = (53933512547 : Int) * 1099511627776 * (2252956768099 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082F00LogDown - (1 : Rat)) / (q11EdgeS002G018082F00LogDown + (1 : Rat))) = N3.frac (53933512547) (2252956768099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082F00LogDown = ((q11EdgeS002G018082F00LogDown - (1 : Rat)) / (q11EdgeS002G018082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082F00LogDown = N3.frac (53933512547) (2252956768099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt23 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53933512547 : Int) * 2252956768099 = (53933512547 : Int) * 2252956768099 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082F00LogDown = q11EdgeS002G018082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082F00LogH0 : Rat := ((11676556957900161133135054835521188354834127494906914331539975843208639717909580819673370821595224649313026937105221041861736268 : Rat) / 11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465)
def q11EdgeS002G018082F00LogH1 : Rat := ((766927330831864345055985359285938437215265790858067544303727741210654269363690409519691727491337187267 : Rat) / 2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465)
def q11EdgeS002G018082F00LogH2 : Rat := ((90662606416554244762256604119289721849144168635178554630730650497872344451168 : Rat) / 453127466397065387865524870259118834782995418507740724714225158958531270954465)
def q11EdgeS002G018082F00LogH3 : Rat := ((2551762499450793564308019818553440081710073767300895 : Rat) / 17854375618918559046472998634672356722238781589207493)
def q11EdgeS002G018082F00LogH4 : Rat := ((55860135602134920562656692 : Rat) / 502505605693386035143306299)
def q11EdgeS002G018082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F00LogP1 : Rat := ((2908823775657406427209 : Rat) / 5075814198923091264073801)
def q11EdgeS002G018082F00LogP2 : Rat := ((8461255757829809516038875398485702215529681 : Rat) / 25763889781989262693323230353062563812754374587601)
def q11EdgeS002G018082F00LogP3 : Rat := ((24612301920293476241431599384793956059771721973346638261705490329 : Rat) / 130772717574910645848636326193107888826261304042638015790541171416603541401)
def q11EdgeS002G018082F00LogP4 : Rat := ((71592848999408104139283220435394306513881303004632080686601094901546516695167391961761 : Rat) / 663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201)
def q11EdgeS002G018082F00LogP5 : Rat := ((208250981336528853322437255358967196339811450160283674800684321732372029468350578492403352973554804557955049 : Rat) / 3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001)
def q11EdgeS002G018082F00LogP6 : Rat := ((605765405815681938121008802478355025479951138569447781343180202365520051600878942123299347568152367589734802237091472342312528241 : Rat) / 17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801)
theorem q11EdgeS002G018082F00LogH6_exact : hsum (q11EdgeS002G018082F00LogY ^ 2) 6 0 = q11EdgeS002G018082F00LogH6 := by
  have hBridge1 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt2 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge6 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge8 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082F00LogH5_exact : hsum (q11EdgeS002G018082F00LogY ^ 2) 5 1 = q11EdgeS002G018082F00LogH5 := by
  have hBridge1 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt2 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge6 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge8 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2908823775657406427209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5075814198923091264073801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH6)) = q11EdgeS002G018082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 5 0 q11EdgeS002G018082F00LogH6 q11EdgeS002G018082F00LogH5 q11EdgeS002G018082F00LogH6_exact hBridge32
theorem q11EdgeS002G018082F00LogH4_exact : hsum (q11EdgeS002G018082F00LogY ^ 2) 4 2 = q11EdgeS002G018082F00LogH4 := by
  have hBridge1 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt2 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge6 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge8 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogH4 = N3.frac (55860135602134920562656692) (502505605693386035143306299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55833956188154003904811811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2908823775657406427209 : Int) * (1 : Int) * (55833956188154003904811811 : Int) = (2908823775657406427209 : Int) * 5075814198923091264073801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH5) = N3.frac (2908823775657406427209) (55833956188154003904811811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55833956188154003904811811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502505605693386035143306299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55833956188154003904811811 + (2908823775657406427209 : Int) * 9) * (502505605693386035143306299 : Int) = (55860135602134920562656692 : Int) * 9 * 55833956188154003904811811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH5)) = N3.frac (55860135602134920562656692) (502505605693386035143306299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502505605693386035143306299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502505605693386035143306299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55860135602134920562656692 : Int) * 502505605693386035143306299 = (55860135602134920562656692 : Int) * 502505605693386035143306299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH5)) = q11EdgeS002G018082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 4 1 q11EdgeS002G018082F00LogH5 q11EdgeS002G018082F00LogH4 q11EdgeS002G018082F00LogH5_exact hBridge32
theorem q11EdgeS002G018082F00LogH3_exact : hsum (q11EdgeS002G018082F00LogY ^ 2) 3 3 = q11EdgeS002G018082F00LogH3 := by
  have hBridge1 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt2 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge6 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge8 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogH3 = N3.frac (2551762499450793564308019818553440081710073767300895) (17854375618918559046472998634672356722238781589207493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F00LogH4 = N3.frac (55860135602134920562656692) (502505605693386035143306299) := rfl
  have hInt19 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502505605693386035143306299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2550625088416937006638999804953193817462683084172499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2908823775657406427209 : Int) * (55860135602134920562656692 : Int) * (2550625088416937006638999804953193817462683084172499 : Int) = (162487290550936809860001942892323463912954732628 : Int) * 5075814198923091264073801 * 502505605693386035143306299 := rfl
  have hBridge23 : ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH4) = N3.frac (162487290550936809860001942892323463912954732628) (2550625088416937006638999804953193817462683084172499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2550625088416937006638999804953193817462683084172499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17854375618918559046472998634672356722238781589207493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2550625088416937006638999804953193817462683084172499 + (162487290550936809860001942892323463912954732628 : Int) * 7) * (17854375618918559046472998634672356722238781589207493 : Int) = (2551762499450793564308019818553440081710073767300895 : Int) * 7 * 2550625088416937006638999804953193817462683084172499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH4)) = N3.frac (2551762499450793564308019818553440081710073767300895) (17854375618918559046472998634672356722238781589207493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17854375618918559046472998634672356722238781589207493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17854375618918559046472998634672356722238781589207493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2551762499450793564308019818553440081710073767300895 : Int) * 17854375618918559046472998634672356722238781589207493 = (2551762499450793564308019818553440081710073767300895 : Int) * 17854375618918559046472998634672356722238781589207493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH4)) = q11EdgeS002G018082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 3 2 q11EdgeS002G018082F00LogH4 q11EdgeS002G018082F00LogH3 q11EdgeS002G018082F00LogH4_exact hBridge32
theorem q11EdgeS002G018082F00LogH2_exact : hsum (q11EdgeS002G018082F00LogY ^ 2) 2 4 = q11EdgeS002G018082F00LogH2 := by
  have hBridge1 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt2 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge6 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge8 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogH2 = N3.frac (90662606416554244762256604119289721849144168635178554630730650497872344451168) (453127466397065387865524870259118834782995418507740724714225158958531270954465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F00LogH3 = N3.frac (2551762499450793564308019818553440081710073767300895) (17854375618918559046472998634672356722238781589207493) := rfl
  have hInt19 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17854375618918559046472998634672356722238781589207493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90625493279413077573104974051823766956599083701548144942845031791706254190893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2908823775657406427209 : Int) * (2551762499450793564308019818553440081710073767300895 : Int) * (90625493279413077573104974051823766956599083701548144942845031791706254190893 : Int) = (7422627428233437830326013493190978509016986726081937577123741233218052055 : Int) * 5075814198923091264073801 * 17854375618918559046472998634672356722238781589207493 := rfl
  have hBridge23 : ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH3) = N3.frac (7422627428233437830326013493190978509016986726081937577123741233218052055) (90625493279413077573104974051823766956599083701548144942845031791706254190893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90625493279413077573104974051823766956599083701548144942845031791706254190893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453127466397065387865524870259118834782995418507740724714225158958531270954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90625493279413077573104974051823766956599083701548144942845031791706254190893 + (7422627428233437830326013493190978509016986726081937577123741233218052055 : Int) * 5) * (453127466397065387865524870259118834782995418507740724714225158958531270954465 : Int) = (90662606416554244762256604119289721849144168635178554630730650497872344451168 : Int) * 5 * 90625493279413077573104974051823766956599083701548144942845031791706254190893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH3)) = N3.frac (90662606416554244762256604119289721849144168635178554630730650497872344451168) (453127466397065387865524870259118834782995418507740724714225158958531270954465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453127466397065387865524870259118834782995418507740724714225158958531270954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453127466397065387865524870259118834782995418507740724714225158958531270954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90662606416554244762256604119289721849144168635178554630730650497872344451168 : Int) * 453127466397065387865524870259118834782995418507740724714225158958531270954465 = (90662606416554244762256604119289721849144168635178554630730650497872344451168 : Int) * 453127466397065387865524870259118834782995418507740724714225158958531270954465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH3)) = q11EdgeS002G018082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 2 3 q11EdgeS002G018082F00LogH3 q11EdgeS002G018082F00LogH2 q11EdgeS002G018082F00LogH3_exact hBridge32
theorem q11EdgeS002G018082F00LogH1_exact : hsum (q11EdgeS002G018082F00LogY ^ 2) 1 5 = q11EdgeS002G018082F00LogH1 := by
  have hBridge1 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt2 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge6 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge8 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogH1 = N3.frac (766927330831864345055985359285938437215265790858067544303727741210654269363690409519691727491337187267) (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F00LogH2 = N3.frac (90662606416554244762256604119289721849144168635178554630730650497872344451168) (453127466397065387865524870259118834782995418507740724714225158958531270954465) := rfl
  have hInt19 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453127466397065387865524870259118834782995418507740724714225158958531270954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2908823775657406427209 : Int) * (90662606416554244762256604119289721849144168635178554630730650497872344451168 : Int) * (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 : Int) = (263721545107542720907383917154851294754454889208217933856814993140991921715561539941010950847030112 : Int) * 5075814198923091264073801 * 453127466397065387865524870259118834782995418507740724714225158958531270954465 := rfl
  have hBridge23 : ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH2) = N3.frac (263721545107542720907383917154851294754454889208217933856814993140991921715561539941010950847030112) (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 + (263721545107542720907383917154851294754454889208217933856814993140991921715561539941010950847030112 : Int) * 3) * (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 : Int) = (766927330831864345055985359285938437215265790858067544303727741210654269363690409519691727491337187267 : Int) * 3 * 2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH2)) = N3.frac (766927330831864345055985359285938437215265790858067544303727741210654269363690409519691727491337187267) (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (766927330831864345055985359285938437215265790858067544303727741210654269363690409519691727491337187267 : Int) * 2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 = (766927330831864345055985359285938437215265790858067544303727741210654269363690409519691727491337187267 : Int) * 2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH2)) = q11EdgeS002G018082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 1 4 q11EdgeS002G018082F00LogH2 q11EdgeS002G018082F00LogH1 q11EdgeS002G018082F00LogH2_exact hBridge32
theorem q11EdgeS002G018082F00LogH0_exact : hsum (q11EdgeS002G018082F00LogY ^ 2) 0 6 = q11EdgeS002G018082F00LogH0 := by
  have hBridge1 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt2 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge6 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge8 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F00LogH0 = N3.frac (11676556957900161133135054835521188354834127494906914331539975843208639717909580819673370821595224649313026937105221041861736268) (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F00LogH1 = N3.frac (766927330831864345055985359285938437215265790858067544303727741210654269363690409519691727491337187267) (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465) := rfl
  have hInt19 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2908823775657406427209 : Int) * (766927330831864345055985359285938437215265790858067544303727741210654269363690409519691727491337187267 : Int) * (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 : Int) = (2230856454125200490964764608118664847487290924834537370227871073475312395919912760418071645551141337165030097704117837147803 : Int) * 5075814198923091264073801 * 2299990827860270407005233926106350757761534007906577979109612778652539832325924543939252149621470471465 := rfl
  have hBridge23 : ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH1) = N3.frac (2230856454125200490964764608118664847487290924834537370227871073475312395919912760418071645551141337165030097704117837147803) (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 + (2230856454125200490964764608118664847487290924834537370227871073475312395919912760418071645551141337165030097704117837147803 : Int) * 1) * (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 : Int) = (11676556957900161133135054835521188354834127494906914331539975843208639717909580819673370821595224649313026937105221041861736268 : Int) * 1 * 11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH1)) = N3.frac (11676556957900161133135054835521188354834127494906914331539975843208639717909580819673370821595224649313026937105221041861736268) (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11676556957900161133135054835521188354834127494906914331539975843208639717909580819673370821595224649313026937105221041861736268 : Int) * 11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 = (11676556957900161133135054835521188354834127494906914331539975843208639717909580819673370821595224649313026937105221041861736268 : Int) * 11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F00LogY ^ 2) * q11EdgeS002G018082F00LogH1)) = q11EdgeS002G018082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 0 5 q11EdgeS002G018082F00LogH1 q11EdgeS002G018082F00LogH0 q11EdgeS002G018082F00LogH1_exact hBridge32
theorem q11EdgeS002G018082F00LogP0_exact : (q11EdgeS002G018082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F00LogP0 := by
  have hBridge1 : q11EdgeS002G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082F00LogP1_exact : (q11EdgeS002G018082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F00LogP1 := by
  have hBridge1 : q11EdgeS002G018082F00LogP1 = N3.frac (2908823775657406427209) (5075814198923091264073801) := rfl
  have hBridge2 : q11EdgeS002G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt4 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge8 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge10 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2908823775657406427209 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 1 * 5075814198923091264073801 := rfl
  have hBridge15 : (q11EdgeS002G018082F00LogP0 * (q11EdgeS002G018082F00LogY ^ 2)) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2908823775657406427209 : Int) * 5075814198923091264073801 = (2908823775657406427209 : Int) * 5075814198923091264073801 := rfl
  have hBridge19 : (q11EdgeS002G018082F00LogP0 * (q11EdgeS002G018082F00LogY ^ 2)) = q11EdgeS002G018082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 0 q11EdgeS002G018082F00LogP0 q11EdgeS002G018082F00LogP1 q11EdgeS002G018082F00LogP0_exact hBridge19
theorem q11EdgeS002G018082F00LogP2_exact : (q11EdgeS002G018082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F00LogP2 := by
  have hBridge1 : q11EdgeS002G018082F00LogP2 = N3.frac (8461255757829809516038875398485702215529681) (25763889781989262693323230353062563812754374587601) := rfl
  have hBridge2 : q11EdgeS002G018082F00LogP1 = N3.frac (2908823775657406427209) (5075814198923091264073801) := rfl
  have hBridge3 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt4 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge8 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge10 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge9.trans hBridge8
  have hInt11 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25763889781989262693323230353062563812754374587601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2908823775657406427209 : Int) * (2908823775657406427209 : Int) * (25763889781989262693323230353062563812754374587601 : Int) = (8461255757829809516038875398485702215529681 : Int) * 5075814198923091264073801 * 5075814198923091264073801 := rfl
  have hBridge15 : (q11EdgeS002G018082F00LogP1 * (q11EdgeS002G018082F00LogY ^ 2)) = N3.frac (8461255757829809516038875398485702215529681) (25763889781989262693323230353062563812754374587601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25763889781989262693323230353062563812754374587601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25763889781989262693323230353062563812754374587601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8461255757829809516038875398485702215529681 : Int) * 25763889781989262693323230353062563812754374587601 = (8461255757829809516038875398485702215529681 : Int) * 25763889781989262693323230353062563812754374587601 := rfl
  have hBridge19 : (q11EdgeS002G018082F00LogP1 * (q11EdgeS002G018082F00LogY ^ 2)) = q11EdgeS002G018082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 1 q11EdgeS002G018082F00LogP1 q11EdgeS002G018082F00LogP2 q11EdgeS002G018082F00LogP1_exact hBridge19
theorem q11EdgeS002G018082F00LogP3_exact : (q11EdgeS002G018082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F00LogP3 := by
  have hBridge1 : q11EdgeS002G018082F00LogP3 = N3.frac (24612301920293476241431599384793956059771721973346638261705490329) (130772717574910645848636326193107888826261304042638015790541171416603541401) := rfl
  have hBridge2 : q11EdgeS002G018082F00LogP2 = N3.frac (8461255757829809516038875398485702215529681) (25763889781989262693323230353062563812754374587601) := rfl
  have hBridge3 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt4 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge8 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge10 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge9.trans hBridge8
  have hInt11 : (25763889781989262693323230353062563812754374587601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130772717574910645848636326193107888826261304042638015790541171416603541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8461255757829809516038875398485702215529681 : Int) * (2908823775657406427209 : Int) * (130772717574910645848636326193107888826261304042638015790541171416603541401 : Int) = (24612301920293476241431599384793956059771721973346638261705490329 : Int) * 25763889781989262693323230353062563812754374587601 * 5075814198923091264073801 := rfl
  have hBridge15 : (q11EdgeS002G018082F00LogP2 * (q11EdgeS002G018082F00LogY ^ 2)) = N3.frac (24612301920293476241431599384793956059771721973346638261705490329) (130772717574910645848636326193107888826261304042638015790541171416603541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130772717574910645848636326193107888826261304042638015790541171416603541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130772717574910645848636326193107888826261304042638015790541171416603541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24612301920293476241431599384793956059771721973346638261705490329 : Int) * 130772717574910645848636326193107888826261304042638015790541171416603541401 = (24612301920293476241431599384793956059771721973346638261705490329 : Int) * 130772717574910645848636326193107888826261304042638015790541171416603541401 := rfl
  have hBridge19 : (q11EdgeS002G018082F00LogP2 * (q11EdgeS002G018082F00LogY ^ 2)) = q11EdgeS002G018082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 2 q11EdgeS002G018082F00LogP2 q11EdgeS002G018082F00LogP3 q11EdgeS002G018082F00LogP2_exact hBridge19
theorem q11EdgeS002G018082F00LogP4_exact : (q11EdgeS002G018082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F00LogP4 := by
  have hBridge1 : q11EdgeS002G018082F00LogP4 = N3.frac (71592848999408104139283220435394306513881303004632080686601094901546516695167391961761) (663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201) := rfl
  have hBridge2 : q11EdgeS002G018082F00LogP3 = N3.frac (24612301920293476241431599384793956059771721973346638261705490329) (130772717574910645848636326193107888826261304042638015790541171416603541401) := rfl
  have hBridge3 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt4 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge8 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge10 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge9.trans hBridge8
  have hInt11 : (130772717574910645848636326193107888826261304042638015790541171416603541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24612301920293476241431599384793956059771721973346638261705490329 : Int) * (2908823775657406427209 : Int) * (663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201 : Int) = (71592848999408104139283220435394306513881303004632080686601094901546516695167391961761 : Int) * 130772717574910645848636326193107888826261304042638015790541171416603541401 * 5075814198923091264073801 := rfl
  have hBridge15 : (q11EdgeS002G018082F00LogP3 * (q11EdgeS002G018082F00LogY ^ 2)) = N3.frac (71592848999408104139283220435394306513881303004632080686601094901546516695167391961761) (663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71592848999408104139283220435394306513881303004632080686601094901546516695167391961761 : Int) * 663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201 = (71592848999408104139283220435394306513881303004632080686601094901546516695167391961761 : Int) * 663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201 := rfl
  have hBridge19 : (q11EdgeS002G018082F00LogP3 * (q11EdgeS002G018082F00LogY ^ 2)) = q11EdgeS002G018082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 3 q11EdgeS002G018082F00LogP3 q11EdgeS002G018082F00LogP4 q11EdgeS002G018082F00LogP3_exact hBridge19
theorem q11EdgeS002G018082F00LogP5_exact : (q11EdgeS002G018082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F00LogP5 := by
  have hBridge1 : q11EdgeS002G018082F00LogP5 = N3.frac (208250981336528853322437255358967196339811450160283674800684321732372029468350578492403352973554804557955049) (3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001) := rfl
  have hBridge2 : q11EdgeS002G018082F00LogP4 = N3.frac (71592848999408104139283220435394306513881303004632080686601094901546516695167391961761) (663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201) := rfl
  have hBridge3 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt4 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge8 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge10 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge9.trans hBridge8
  have hInt11 : (663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71592848999408104139283220435394306513881303004632080686601094901546516695167391961761 : Int) * (2908823775657406427209 : Int) * (3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001 : Int) = (208250981336528853322437255358967196339811450160283674800684321732372029468350578492403352973554804557955049 : Int) * 663778016698490737952448463522756351446330161011999416770451018370141365750627574008442178822935201 * 5075814198923091264073801 := rfl
  have hBridge15 : (q11EdgeS002G018082F00LogP4 * (q11EdgeS002G018082F00LogY ^ 2)) = N3.frac (208250981336528853322437255358967196339811450160283674800684321732372029468350578492403352973554804557955049) (3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208250981336528853322437255358967196339811450160283674800684321732372029468350578492403352973554804557955049 : Int) * 3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001 = (208250981336528853322437255358967196339811450160283674800684321732372029468350578492403352973554804557955049 : Int) * 3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001 := rfl
  have hBridge19 : (q11EdgeS002G018082F00LogP4 * (q11EdgeS002G018082F00LogY ^ 2)) = q11EdgeS002G018082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 4 q11EdgeS002G018082F00LogP4 q11EdgeS002G018082F00LogP5 q11EdgeS002G018082F00LogP4_exact hBridge19
theorem q11EdgeS002G018082F00LogP6_exact : (q11EdgeS002G018082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F00LogP6 := by
  have hBridge1 : q11EdgeS002G018082F00LogP6 = N3.frac (605765405815681938121008802478355025479951138569447781343180202365520051600878942123299347568152367589734802237091472342312528241) (17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801) := rfl
  have hBridge2 : q11EdgeS002G018082F00LogP5 = N3.frac (208250981336528853322437255358967196339811450160283674800684321732372029468350578492403352973554804557955049) (3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001) := rfl
  have hBridge3 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hInt4 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge8 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge10 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge9.trans hBridge8
  have hInt11 : (3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208250981336528853322437255358967196339811450160283674800684321732372029468350578492403352973554804557955049 : Int) * (2908823775657406427209 : Int) * (17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801 : Int) = (605765405815681938121008802478355025479951138569447781343180202365520051600878942123299347568152367589734802237091472342312528241 : Int) * 3369213882091208061369145763611275523805668168537396765994155258913467360898603436338514502149977924379758126120495504769001 * 5075814198923091264073801 := rfl
  have hBridge15 : (q11EdgeS002G018082F00LogP5 * (q11EdgeS002G018082F00LogY ^ 2)) = N3.frac (605765405815681938121008802478355025479951138569447781343180202365520051600878942123299347568152367589734802237091472342312528241) (17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (605765405815681938121008802478355025479951138569447781343180202365520051600878942123299347568152367589734802237091472342312528241 : Int) * 17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801 = (605765405815681938121008802478355025479951138569447781343180202365520051600878942123299347568152367589734802237091472342312528241 : Int) * 17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801 := rfl
  have hBridge19 : (q11EdgeS002G018082F00LogP5 * (q11EdgeS002G018082F00LogY ^ 2)) = q11EdgeS002G018082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00LogY ^ 2) 5 q11EdgeS002G018082F00LogP5 q11EdgeS002G018082F00LogP6 q11EdgeS002G018082F00LogP5_exact hBridge19
def q11EdgeS002G018082F00LogPositive : QI := ⟨((2339022612493 : Rat) / 1099511627776), ((2339022612495 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082F00LogPositive_exact : logPos q11EdgeS002G018082F00LogArgument q11EdgeS002G018082F00LogK = q11EdgeS002G018082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082F00LogArgument q11EdgeS002G018082F00LogK q11EdgeS002G018082F00LogDown q11EdgeS002G018082F00LogUp q11EdgeS002G018082F00LogY q11EdgeS002G018082F00LogH0 q11EdgeS002G018082F00LogP6 q11EdgeS002G018082F00LogPositive
    q11EdgeS002G018082F00LogDown_exact q11EdgeS002G018082F00LogUp_exact q11EdgeS002G018082F00LogY_exact q11EdgeS002G018082F00LogH0_exact q11EdgeS002G018082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F00LogDown = N3.frac (1153445140323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082F00LogUp = N3.frac (288361285081) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G018082F00LogY = N3.frac (53933512547) (2252956768099) := rfl
  have hBridge7 : q11EdgeS002G018082F00LogH0 = N3.frac (11676556957900161133135054835521188354834127494906914331539975843208639717909580819673370821595224649313026937105221041861736268) (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465) := rfl
  have hBridge8 : q11EdgeS002G018082F00LogP6 = N3.frac (605765405815681938121008802478355025479951138569447781343180202365520051600878942123299347568152367589734802237091472342312528241) (17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1153445140323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153445140322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2252956768099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2252956768098 rfl
  have hInt15 : (0 : Int) * 2252956768099 ≤ (53933512547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53933512547 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G018082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53933512547 : Int) * (11676556957900161133135054835521188354834127494906914331539975843208639717909580819673370821595224649313026937105221041861736268 : Int) * (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 : Int) = (629757731194668491247261217417115033419796703350359742697165404971770074964678917749364289648289747179007813242913418920458365249382954596 : Int) * 2252956768099 * 11674326101446035932644090070913069689986640203982079794169747972135164405513660906912952749949673507975861907007516924024588465 := rfl
  have hBridge21 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0) = N3.frac (629757731194668491247261217417115033419796703350359742697165404971770074964678917749364289648289747179007813242913418920458365249382954596) (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (629757731194668491247261217417115033419796703350359742697165404971770074964678917749364289648289747179007813242913418920458365249382954596 : Int) * (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 : Int) = (1259515462389336982494522434834230066839593406700719485394330809943540149929357835498728579296579494358015626485826837840916730498765909192 : Int) * 1 * 26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) = N3.frac (1259515462389336982494522434834230066839593406700719485394330809943540149929357835498728579296579494358015626485826837840916730498765909192) (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38528948419809041798742507171266527270414942323766131862152303521587405582980479660303694789136320153119115098445276517147524756516451465432323223266148010405299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53933512547 : Int) * (605765405815681938121008802478355025479951138569447781343180202365520051600878942123299347568152367589734802237091472342312528241 : Int) * (38528948419809041798742507171266527270414942323766131862152303521587405582980479660303694789136320153119115098445276517147524756516451465432323223266148010405299 : Int) = (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827 : Int) * 2252956768099 * 17101503661927343710224136952438111636291979337161087463784549576706629097148535865596329870827900189830519188929263607353662127345551849854721042801 := rfl
  have hBridge31 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) = N3.frac (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827) (38528948419809041798742507171266527270414942323766131862152303521587405582980479660303694789136320153119115098445276517147524756516451465432323223266148010405299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2252956768099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53933512547 : Int) * (53933512547 : Int) * (5075814198923091264073801 : Int) = (2908823775657406427209 : Int) * 2252956768099 * 2252956768099 := rfl
  have hBridge36 : (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) = N3.frac (2908823775657406427209) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G018082F00LogY ^ 2) = (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogY) := pow_two q11EdgeS002G018082F00LogY
  have hBridge38 : (q11EdgeS002G018082F00LogY ^ 2) = N3.frac (2908823775657406427209) (5075814198923091264073801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5075814198923091264073801 - (2908823775657406427209 : Int) * 1) * (5075814198923091264073801 : Int) = (5072905375147433857646592 : Int) * 1 * 5075814198923091264073801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2)) = N3.frac (5072905375147433857646592) (5075814198923091264073801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38528948419809041798742507171266527270414942323766131862152303521587405582980479660303694789136320153119115098445276517147524756516451465432323223266148010405299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5075814198923091264073801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38506868430900386211425338969737508601082502090005582077792658657266043981396016551067979840255570846833751073007478034388891524238390794316833354245532033220608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5072905375147433857646592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827 : Int) * 5075814198923091264073801 * (38506868430900386211425338969737508601082502090005582077792658657266043981396016551067979840255570846833751073007478034388891524238390794316833354245532033220608 : Int) = (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827 : Int) * 38528948419809041798742507171266527270414942323766131862152303521587405582980479660303694789136320153119115098445276517147524756516451465432323223266148010405299 * (5072905375147433857646592 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))) = N3.frac (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827) (38506868430900386211425338969737508601082502090005582077792658657266043981396016551067979840255570846833751073007478034388891524238390794316833354245532033220608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38506868430900386211425338969737508601082502090005582077792658657266043981396016551067979840255570846833751073007478034388891524238390794316833354245532033220608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827 : Int) * (19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304 : Int) = (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827 : Int) * 1 * 38506868430900386211425338969737508601082502090005582077792658657266043981396016551067979840255570846833751073007478034388891524238390794316833354245532033220608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2)))) = N3.frac (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827) (19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G018082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G018082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G018082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G018082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((288361285081 : Int) * 1099511627776 - (1153445140323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G018082F00LogUp - q11EdgeS002G018082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1153445140323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1153445140323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1153445140323 : Int) = (1 : Int) * 1099511627776 * (1153445140323 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G018082F00LogUp - q11EdgeS002G018082F00LogDown) / q11EdgeS002G018082F00LogDown) = N3.frac (1) (1153445140323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (352979627283253540271398940555927162176589602491717835713099371024938736496130151718123148535676066095976051502568548648564838972185248947904305747250710304522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1259515462389336982494522434834230066839593406700719485394330809943540149929357835498728579296579494358015626485826837840916730498765909192 : Int) * 19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304 - (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827 : Int) * 26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035) * (352979627283253540271398940555927162176589602491717835713099371024938736496130151718123148535676066095976051502568548648564838972185248947904305747250710304522240 : Int) = (16903181902741198794555355443677710439498355578494315517480472894656122403057211017032235455492209878459840491031427224042974357422440422614536700868357649458393 : Int) * 26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 * 19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) = N3.frac (16903181902741198794555355443677710439498355578494315517480472894656122403057211017032235455492209878459840491031427224042974357422440422614536700868357649458393) (352979627283253540271398940555927162176589602491717835713099371024938736496130151718123148535676066095976051502568548648564838972185248947904305747250710304522240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G018082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (352979627283253540271398940555927162176589602491717835713099371024938736496130151718123148535676066095976051502568548648564838972185248947904305747250710304522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33662760475468973185672658973305431573542557000324042865095078566068528794873252078831019261901480302426915312058310379845127007692837614813261580205031424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((16903181902741198794555355443677710439498355578494315517480472894656122403057211017032235455492209878459840491031427224042974357422440422614536700868357649458393 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 352979627283253540271398940555927162176589602491717835713099371024938736496130151718123148535676066095976051502568548648564838972185248947904305747250710304522240) * (33662760475468973185672658973305431573542557000324042865095078566068528794873252078831019261901480302426915312058310379845127007692837614813261580205031424000000000000000000000 : Int) = (71611755584926969207574978110966758199588724611922788766989208244941054103289271682604195216835980932443258734782204066568620980206977797882956929482896426891384110018330375049 : Int) * 352979627283253540271398940555927162176589602491717835713099371024938736496130151718123148535676066095976051502568548648564838972185248947904305747250710304522240 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) + ((q11EdgeS002G018082F00LogK : Rat) * L2.lo)) = N3.frac (71611755584926969207574978110966758199588724611922788766989208244941054103289271682604195216835980932443258734782204066568620980206977797882956929482896426891384110018330375049) (33662760475468973185672658973305431573542557000324042865095078566068528794873252078831019261901480302426915312058310379845127007692837614813261580205031424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1058938881849760620814196821667781486529768807475153507139298113074816209488390455154369445607028198287928154507705645945694516916555746843712917241752130913566720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1259515462389336982494522434834230066839593406700719485394330809943540149929357835498728579296579494358015626485826837840916730498765909192 : Int) * 19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304 + (32671056115098628579010705852763805462643449428982247545933721957162774783196091861235052183103859655008718104856736592360816220881265339827 : Int) * 26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035) * (1058938881849760620814196821667781486529768807475153507139298113074816209488390455154369445607028198287928154507705645945694516916555746843712917241752130913566720 : Int) = (50709545708223596387259882503693980462186244379286965153332198121156414439224342466384611592628199740115377213235706234179882063801562293003299886902012135756149 : Int) * 26301752003247659525264852417796965214731456776451004603185006534298999107436080132832407314647710911429537741315582209649482556114915378035 * 19253434215450193105712669484868754300541251045002791038896329328633021990698008275533989920127785423416875536503739017194445762119195397158416677122766016610304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) = N3.frac (50709545708223596387259882503693980462186244379286965153332198121156414439224342466384611592628199740115377213235706234179882063801562293003299886902012135756149) (1058938881849760620814196821667781486529768807475153507139298113074816209488390455154369445607028198287928154507705645945694516916555746843712917241752130913566720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1058938881849760620814196821667781486529768807475153507139298113074816209488390455154369445607028198287928154507705645945694516916555746843712917241752130913566720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1153445140323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (117659875761084513423799646851975720725529867497239278571033123674979578832043383906041049511892022031992017167522849549521612990728416315968101915750236768174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50709545708223596387259882503693980462186244379286965153332198121156414439224342466384611592628199740115377213235706234179882063801562293003299886902012135756149 : Int) * 1153445140323 + (1 : Int) * 1058938881849760620814196821667781486529768807475153507139298113074816209488390455154369445607028198287928154507705645945694516916555746843712917241752130913566720) * (117659875761084513423799646851975720725529867497239278571033123674979578832043383906041049511892022031992017167522849549521612990728416315968101915750236768174080 : Int) = (5634393967682406943058687131673532888318444615176936986754679614222170971161097271868853194851892861663376846028722800641084328792924379856345588385287970097421 : Int) * 1058938881849760620814196821667781486529768807475153507139298113074816209488390455154369445607028198287928154507705645945694516916555746843712917241752130913566720 * 1153445140323 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) + ((q11EdgeS002G018082F00LogUp - q11EdgeS002G018082F00LogDown) / q11EdgeS002G018082F00LogDown)) = N3.frac (5634393967682406943058687131673532888318444615176936986754679614222170971161097271868853194851892861663376846028722800641084328792924379856345588385287970097421) (117659875761084513423799646851975720725529867497239278571033123674979578832043383906041049511892022031992017167522849549521612990728416315968101915750236768174080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G018082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (117659875761084513423799646851975720725529867497239278571033123674979578832043383906041049511892022031992017167522849549521612990728416315968101915750236768174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11220920158489657728557552991101810524514185666774680955031692855356176264957750692943673087300493434142305104019436793281709002564279204937753860068343808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5634393967682406943058687131673532888318444615176936986754679614222170971161097271868853194851892861663376846028722800641084328792924379856345588385287970097421 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 117659875761084513423799646851975720725529867497239278571033123674979578832043383906041049511892022031992017167522849549521612990728416315968101915750236768174080) * (11220920158489657728557552991101810524514185666774680955031692855356176264957750692943673087300493434142305104019436793281709002564279204937753860068343808000000000000000000000 : Int) = (23870585194985384581047727181436012373135587058875394772550522327485359557204942460067523523185790843450574372720451783791567163876824629364947924108461953637383230931204479357 : Int) * 117659875761084513423799646851975720725529867497239278571033123674979578832043383906041049511892022031992017167522849549521612990728416315968101915750236768174080 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) + ((q11EdgeS002G018082F00LogUp - q11EdgeS002G018082F00LogDown) / q11EdgeS002G018082F00LogDown)) + ((q11EdgeS002G018082F00LogK : Rat) * L2.hi)) = N3.frac (23870585194985384581047727181436012373135587058875394772550522327485359557204942460067523523185790843450574372720451783791567163876824629364947924108461953637383230931204479357) (11220920158489657728557552991101810524514185666774680955031692855356176264957750692943673087300493434142305104019436793281709002564279204937753860068343808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33662760475468973185672658973305431573542557000324042865095078566068528794873252078831019261901480302426915312058310379845127007692837614813261580205031424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2339022612493 : Int) * 33662760475468973185672658973305431573542557000324042865095078566068528794873252078831019261901480302426915312058310379845127007692837614813261580205031424000000000000000000000 ≤ (71611755584926969207574978110966758199588724611922788766989208244941054103289271682604195216835980932443258734782204066568620980206977797882956929482896426891384110018330375049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22570423386765463093900158281234157977711184547304903577879988423440161303367250130997635669802518828417972253062970481866089658847962590480240334919942323915499867870565761024 rfl
  have hInt114 : (71611755584926969207574978110966758199588724611922788766989208244941054103289271682604195216835980932443258734782204066568620980206977797882956929482896426891384110018330375049 : Int) * 1099511627776 < ((2339022612493 : Int)+1) * 33662760475468973185672658973305431573542557000324042865095078566068528794873252078831019261901480302426915312058310379845127007692837614813261580205031424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11092337088703510091772500692071273595831372453019139287215090142628367491506001947833383592098961474008943058995339897979037348844875024333021245285089100084500132129434238975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) + ((q11EdgeS002G018082F00LogK : Rat) * L2.lo))) = N3.frac (2339022612493) 1099511627776 := root129_rdn_cert (2339022612493 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11220920158489657728557552991101810524514185666774680955031692855356176264957750692943673087300493434142305104019436793281709002564279204937753860068343808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2339022612495 : Int)-1) * 11220920158489657728557552991101810524514185666774680955031692855356176264957750692943673087300493434142305104019436793281709002564279204937753860068343808000000000000000000000 < (23870585194985384581047727181436012373135587058875394772550522327485359557204942460067523523185790843450574372720451783791567163876824629364947924108461953637383230931204479357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6998799706592805323069664990231031795162072030048930389861963411211702758211632005300681213388796581240601826500006573259903897599522764576677043655943134294749370117659820031 rfl
  have hInt118 : (23870585194985384581047727181436012373135587058875394772550522327485359557204942460067523523185790843450574372720451783791567163876824629364947924108461953637383230931204479357 : Int) * 1099511627776 ≤ (2339022612495 : Int) * 11220920158489657728557552991101810524514185666774680955031692855356176264957750692943673087300493434142305104019436793281709002564279204937753860068343808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4222120451896852405487888000870778729352113636725750565169729444144473506746118687642991873911696852901703277519430220021805104964756440361076816412400673705250629882340179968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) + ((q11EdgeS002G018082F00LogUp - q11EdgeS002G018082F00LogDown) / q11EdgeS002G018082F00LogDown)) + ((q11EdgeS002G018082F00LogK : Rat) * L2.hi))) = N3.frac (2339022612495) 1099511627776 := root129_rup_cert (2339022612495 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G018082F00LogPositive.lo = N3.frac (2339022612493) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G018082F00LogPositive.hi = N3.frac (2339022612495) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2339022612493 : Int) * 1099511627776 = (2339022612493 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) + ((q11EdgeS002G018082F00LogK : Rat) * L2.lo))) = q11EdgeS002G018082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2339022612495 : Int) * 1099511627776 = (2339022612495 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F00LogY * q11EdgeS002G018082F00LogP6) / ((1 : Rat) - (q11EdgeS002G018082F00LogY ^ 2))))) + ((q11EdgeS002G018082F00LogUp - q11EdgeS002G018082F00LogDown) / q11EdgeS002G018082F00LogDown)) + ((q11EdgeS002G018082F00LogK : Rat) * L2.hi))) = q11EdgeS002G018082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G018082F00LogValue : QI := ⟨((2339022612493 : Rat) / 1099511627776), ((2339022612495 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082F00LogValue_exact : logI q11EdgeS002G018082F00LogArgument = q11EdgeS002G018082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082F00LogArgument q11EdgeS002G018082F00LogK q11EdgeS002G018082F00LogPositive q11EdgeS002G018082F00LogValue q11EdgeS002G018082F00LogK_exact q11EdgeS002G018082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F00LogArgument = N3.frac (51811889704092452780114638108011358990041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (51811889704092452780114638108011358990041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51811889704092452780114638108011358990040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F00LogPositive.lo = N3.frac (2339022612493) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G018082F00LogPositive.hi = N3.frac (2339022612495) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G018082F00LogValue.lo = N3.frac (2339022612493) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G018082F00LogValue.hi = N3.frac (2339022612495) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2339022612493 : Int) * 1099511627776 = (2339022612493 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G018082F00LogPositive.lo = q11EdgeS002G018082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2339022612495 : Int) * 1099511627776 = (2339022612495 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G018082F00LogPositive.hi = q11EdgeS002G018082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082F00AtanMagnitude : Rat := ((75739690999127599607 : Rat) / 4513960693750000000)
def q11EdgeS002G018082F00AtanReduced : Rat := ((4513960693750000000 : Rat) / 75739690999127599607)
def q11EdgeS002G018082F00AtanRatio : Rat := ((4513960693750000000 : Rat) / 75739690999127599607)
def q11EdgeS002G018082F00AtanDown : Rat := ((8191134999 : Rat) / 137438953472)
def q11EdgeS002G018082F00AtanUp : Rat := ((65529079993 : Rat) / 1099511627776)
def q11EdgeS002G018082F00AtanIndex : Nat := 0
theorem q11EdgeS002G018082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082F00AtanArgument = q11EdgeS002G018082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082F00AtanArgument = N3.frac (75739690999127599607) (4513960693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt5 : (0 : Int) * 4513960693750000000 ≤ (75739690999127599607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75739690999127599607 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082F00AtanMagnitude = N3.frac (75739690999127599607) (4513960693750000000) := rfl
  have hInt8 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (75739690999127599607 : Int) * 4513960693750000000 = (75739690999127599607 : Int) * 4513960693750000000 := rfl
  have hBridge11 : q11EdgeS002G018082F00AtanArgument = q11EdgeS002G018082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082F00AtanMagnitude = q11EdgeS002G018082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G018082F00AtanMagnitude = N3.frac (75739690999127599607) (4513960693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt5 : (1 : Int) * 4513960693750000000 < (75739690999127599607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71225730305377599606 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4513960693750000000 * (75739690999127599607 : Int) = (4513960693750000000 : Int) * 1 * (75739690999127599607 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082F00AtanMagnitude) = N3.frac (4513960693750000000) (75739690999127599607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082F00AtanReduced = N3.frac (4513960693750000000) (75739690999127599607) := rfl
  have hInt14 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4513960693750000000 : Int) * 75739690999127599607 = (4513960693750000000 : Int) * 75739690999127599607 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082F00AtanMagnitude) = q11EdgeS002G018082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082F00AtanIndex_exact : atIdx q11EdgeS002G018082F00AtanReduced = q11EdgeS002G018082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G018082F00AtanReduced = N3.frac (4513960693750000000) (75739690999127599607) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (75739690999127599607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75739690999127599606 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4513960693750000000 : Int) * 8 < (1 : Int) * 75739690999127599607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39628005449127599606 rfl
  have hBridge13 : q11EdgeS002G018082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082F00AtanIndex]
theorem q11EdgeS002G018082F00AtanRatio_exact : (q11EdgeS002G018082F00AtanReduced - (q11EdgeS002G018082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082F00AtanReduced * ((q11EdgeS002G018082F00AtanIndex : Rat) / 4)) = q11EdgeS002G018082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G018082F00AtanReduced = N3.frac (4513960693750000000) (75739690999127599607) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4513960693750000000 : Int) * 1 - (0 : Int) * 75739690999127599607) * (75739690999127599607 : Int) = (4513960693750000000 : Int) * 75739690999127599607 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082F00AtanReduced - ((q11EdgeS002G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4513960693750000000) (75739690999127599607) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4513960693750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 75739690999127599607 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082F00AtanReduced * ((q11EdgeS002G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082F00AtanReduced * ((q11EdgeS002G018082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4513960693750000000 : Int) * 1 * (75739690999127599607 : Int) = (4513960693750000000 : Int) * 75739690999127599607 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F00AtanReduced - ((q11EdgeS002G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F00AtanReduced * ((q11EdgeS002G018082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4513960693750000000) (75739690999127599607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082F00AtanRatio = N3.frac (4513960693750000000) (75739690999127599607) := rfl
  have hInt35 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (75739690999127599607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4513960693750000000 : Int) * 75739690999127599607 = (4513960693750000000 : Int) * 75739690999127599607 := rfl
  have hBridge38 : ((q11EdgeS002G018082F00AtanReduced - ((q11EdgeS002G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F00AtanReduced * ((q11EdgeS002G018082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082F00AtanDown_exact : rdn q11EdgeS002G018082F00AtanRatio = q11EdgeS002G018082F00AtanDown := by
  have hBridge1 : q11EdgeS002G018082F00AtanRatio = N3.frac (4513960693750000000) (75739690999127599607) := rfl
  have hInt2 : 0 < (75739690999127599607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65529079992 : Int) * 75739690999127599607 ≤ (4513960693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50749852737949236856 rfl
  have hInt4 : (4513960693750000000 : Int) * 1099511627776 < ((65529079992 : Int)+1) * 75739690999127599607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24989838261178362750 rfl
  have hBridge5 : (rdn q11EdgeS002G018082F00AtanRatio) = N3.frac (65529079992) 1099511627776 := root129_rdn_cert (65529079992 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65529079992 : Int) * 137438953472 = (8191134999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082F00AtanRatio) = q11EdgeS002G018082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082F00AtanUp_exact : rup q11EdgeS002G018082F00AtanRatio = q11EdgeS002G018082F00AtanUp := by
  have hBridge1 : q11EdgeS002G018082F00AtanRatio = N3.frac (4513960693750000000) (75739690999127599607) := rfl
  have hInt2 : 0 < (75739690999127599607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65529079993 : Int)-1) * 75739690999127599607 < (4513960693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50749852737949236855 rfl
  have hInt4 : (4513960693750000000 : Int) * 1099511627776 ≤ (65529079993 : Int) * 75739690999127599607 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24989838261178362751 rfl
  have hBridge5 : (rup q11EdgeS002G018082F00AtanRatio) = N3.frac (65529079993) 1099511627776 := root129_rup_cert (65529079993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F00AtanUp = N3.frac (65529079993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65529079993 : Int) * 1099511627776 = (65529079993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082F00AtanRatio) = q11EdgeS002G018082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082F00AtanH0 : Rat := ((924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G018082F00AtanH1 : Rat := ((48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G018082F00AtanH2 : Rat := ((517665890119291491876334167588220380243043243438686597884316235647053 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G018082F00AtanH3 : Rat := ((3914119501933238663134737588646358279818500071 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G018082F00AtanH4 : Rat := ((207180273013117804832615 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G018082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F00AtanP1 : Rat := ((67094692571842730001 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G018082F00AtanP2 : Rat := ((4501697771310088010716617238996585460001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G018082F00AtanP3 : Rat := ((302040028017399934757302235292136036814031922056274228190001 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G018082F00AtanP4 : Rat := ((20265282824218213454409794449292395011452854146942378660566934773561404770920001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G018082F00AtanP5 : Rat := ((1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G018082F00AtanP6 : Rat := ((91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G018082F00AtanH6_exact : hsum (-q11EdgeS002G018082F00AtanDown ^ 2) 6 0 = q11EdgeS002G018082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge8 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (-67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082F00AtanH5_exact : hsum (-q11EdgeS002G018082F00AtanDown ^ 2) 5 1 = q11EdgeS002G018082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge8 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (-67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-67094692571842730001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH6)) = q11EdgeS002G018082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F00AtanDown ^ 2) 5 0 q11EdgeS002G018082F00AtanH6 q11EdgeS002G018082F00AtanH5 q11EdgeS002G018082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7977f1e1c77366f4 : q11EdgeS002G018082F00AtanH4 = N3.frac (207180273013117804832615) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanH4_exact : hsum (-q11EdgeS002G018082F00AtanDown ^ 2) 4 2 = q11EdgeS002G018082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge8 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (-67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F00AtanH4 = N3.frac (207180273013117804832615) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7977f1e1c77366f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67094692571842730001 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-67094692571842730001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH5) = N3.frac (-67094692571842730001) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-67094692571842730001 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207180273013117804832615 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH5)) = N3.frac (207180273013117804832615) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207180273013117804832615 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207180273013117804832615 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH5)) = q11EdgeS002G018082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F00AtanDown ^ 2) 4 1 q11EdgeS002G018082F00AtanH5 q11EdgeS002G018082F00AtanH4 q11EdgeS002G018082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d46c7c06d649c1f5 : q11EdgeS002G018082F00AtanH3 = N3.frac (3914119501933238663134737588646358279818500071) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanH3_exact : hsum (-q11EdgeS002G018082F00AtanDown ^ 2) 3 3 = q11EdgeS002G018082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge8 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (-67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F00AtanH3 = N3.frac (3914119501933238663134737588646358279818500071) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d46c7c06d649c1f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F00AtanH4 = N3.frac (207180273013117804832615) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7977f1e1c77366f4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67094692571842730001 : Int) * (207180273013117804832615 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1544521858307287110792689619964763604864735 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH4) = N3.frac (-1544521858307287110792689619964763604864735) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1544521858307287110792689619964763604864735 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3914119501933238663134737588646358279818500071 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH4)) = N3.frac (3914119501933238663134737588646358279818500071) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3914119501933238663134737588646358279818500071 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3914119501933238663134737588646358279818500071 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH4)) = q11EdgeS002G018082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F00AtanDown ^ 2) 3 2 q11EdgeS002G018082F00AtanH4 q11EdgeS002G018082F00AtanH3 q11EdgeS002G018082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c09da7a9914764ef : q11EdgeS002G018082F00AtanH2 = N3.frac (517665890119291491876334167588220380243043243438686597884316235647053) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanH2_exact : hsum (-q11EdgeS002G018082F00AtanDown ^ 2) 2 4 = q11EdgeS002G018082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge8 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (-67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F00AtanH2 = N3.frac (517665890119291491876334167588220380243043243438686597884316235647053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c09da7a9914764ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F00AtanH3 = N3.frac (3914119501933238663134737588646358279818500071) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d46c7c06d649c1f5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-67094692571842730001 : Int) * (3914119501933238663134737588646358279818500071 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-262616644671664834201174567381502044894357339043884475385652330071 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH3) = N3.frac (-262616644671664834201174567381502044894357339043884475385652330071) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-262616644671664834201174567381502044894357339043884475385652330071 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517665890119291491876334167588220380243043243438686597884316235647053 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH3)) = N3.frac (517665890119291491876334167588220380243043243438686597884316235647053) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517665890119291491876334167588220380243043243438686597884316235647053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517665890119291491876334167588220380243043243438686597884316235647053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH3)) = q11EdgeS002G018082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F00AtanDown ^ 2) 2 3 q11EdgeS002G018082F00AtanH3 q11EdgeS002G018082F00AtanH2 q11EdgeS002G018082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1b817f0b8c00dcd : q11EdgeS002G018082F00AtanH1 = N3.frac (48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanH1_exact : hsum (-q11EdgeS002G018082F00AtanDown ^ 2) 1 5 = q11EdgeS002G018082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge8 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (-67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F00AtanH1 = N3.frac (48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a1b817f0b8c00dcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F00AtanH2 = N3.frac (517665890119291491876334167588220380243043243438686597884316235647053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c09da7a9914764ef
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-67094692571842730001 : Int) * (517665890119291491876334167588220380243043243438686597884316235647053 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-34732633752483181739876481333863073518331663808607830385852224453356748716294420210337053 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH2) = N3.frac (-34732633752483181739876481333863073518331663808607830385852224453356748716294420210337053) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-34732633752483181739876481333863073518331663808607830385852224453356748716294420210337053 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH2)) = N3.frac (48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH2)) = q11EdgeS002G018082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F00AtanDown ^ 2) 1 4 q11EdgeS002G018082F00AtanH2 q11EdgeS002G018082F00AtanH1 q11EdgeS002G018082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_42f13b694b038847 : q11EdgeS002G018082F00AtanH0 = N3.frac (924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanH0_exact : hsum (-q11EdgeS002G018082F00AtanDown ^ 2) 0 6 = q11EdgeS002G018082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge8 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (-67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F00AtanH0 = N3.frac (924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_42f13b694b038847
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F00AtanH1 = N3.frac (48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a1b817f0b8c00dcd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-67094692571842730001 : Int) * (48911980279291121905614844933349072779745963231160767539774572889229729779406406231906988201 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1093911426639690711752196895659900981253751969170008631310371019835218316631130538687988931638613579056511906067 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH1) = N3.frac (-1093911426639690711752196895659900981253751969170008631310371019835218316631130538687988931638613579056511906067) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1093911426639690711752196895659900981253751969170008631310371019835218316631130538687988931638613579056511906067 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH1)) = N3.frac (924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F00AtanDown ^ 2)) * q11EdgeS002G018082F00AtanH1)) = q11EdgeS002G018082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F00AtanDown ^ 2) 0 5 q11EdgeS002G018082F00AtanH1 q11EdgeS002G018082F00AtanH0 q11EdgeS002G018082F00AtanH1_exact hBridge33
theorem q11EdgeS002G018082F00AtanP0_exact : (q11EdgeS002G018082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4485e3321a6fe8d7 : q11EdgeS002G018082F00AtanP1 = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanP1_exact : (q11EdgeS002G018082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G018082F00AtanP1 = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4485e3321a6fe8d7
  have hBridge2 : q11EdgeS002G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge10 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (67094692571842730001 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F00AtanP0 * (q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67094692571842730001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (67094692571842730001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F00AtanP0 * (q11EdgeS002G018082F00AtanDown ^ 2)) = q11EdgeS002G018082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00AtanDown ^ 2) 0 q11EdgeS002G018082F00AtanP0 q11EdgeS002G018082F00AtanP1 q11EdgeS002G018082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78ad1096f9c007c2 : q11EdgeS002G018082F00AtanP2 = N3.frac (4501697771310088010716617238996585460001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanP2_exact : (q11EdgeS002G018082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G018082F00AtanP2 = N3.frac (4501697771310088010716617238996585460001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78ad1096f9c007c2
  have hBridge2 : q11EdgeS002G018082F00AtanP1 = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4485e3321a6fe8d7
  have hBridge3 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge10 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67094692571842730001 : Int) * (67094692571842730001 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4501697771310088010716617238996585460001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F00AtanP1 * (q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (4501697771310088010716617238996585460001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4501697771310088010716617238996585460001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4501697771310088010716617238996585460001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F00AtanP1 * (q11EdgeS002G018082F00AtanDown ^ 2)) = q11EdgeS002G018082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00AtanDown ^ 2) 1 q11EdgeS002G018082F00AtanP1 q11EdgeS002G018082F00AtanP2 q11EdgeS002G018082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b9d6ec5335269cb : q11EdgeS002G018082F00AtanP3 = N3.frac (302040028017399934757302235292136036814031922056274228190001) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanP3_exact : (q11EdgeS002G018082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G018082F00AtanP3 = N3.frac (302040028017399934757302235292136036814031922056274228190001) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2b9d6ec5335269cb
  have hBridge2 : q11EdgeS002G018082F00AtanP2 = N3.frac (4501697771310088010716617238996585460001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78ad1096f9c007c2
  have hBridge3 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge10 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4501697771310088010716617238996585460001 : Int) * (67094692571842730001 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (302040028017399934757302235292136036814031922056274228190001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F00AtanP2 * (q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (302040028017399934757302235292136036814031922056274228190001) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302040028017399934757302235292136036814031922056274228190001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (302040028017399934757302235292136036814031922056274228190001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F00AtanP2 * (q11EdgeS002G018082F00AtanDown ^ 2)) = q11EdgeS002G018082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00AtanDown ^ 2) 2 q11EdgeS002G018082F00AtanP2 q11EdgeS002G018082F00AtanP3 q11EdgeS002G018082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb3803cb081dd5d3 : q11EdgeS002G018082F00AtanP4 = N3.frac (20265282824218213454409794449292395011452854146942378660566934773561404770920001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanP4_exact : (q11EdgeS002G018082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G018082F00AtanP4 = N3.frac (20265282824218213454409794449292395011452854146942378660566934773561404770920001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cb3803cb081dd5d3
  have hBridge2 : q11EdgeS002G018082F00AtanP3 = N3.frac (302040028017399934757302235292136036814031922056274228190001) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2b9d6ec5335269cb
  have hBridge3 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge10 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302040028017399934757302235292136036814031922056274228190001 : Int) * (67094692571842730001 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (20265282824218213454409794449292395011452854146942378660566934773561404770920001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F00AtanP3 * (q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (20265282824218213454409794449292395011452854146942378660566934773561404770920001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20265282824218213454409794449292395011452854146942378660566934773561404770920001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (20265282824218213454409794449292395011452854146942378660566934773561404770920001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F00AtanP3 * (q11EdgeS002G018082F00AtanDown ^ 2)) = q11EdgeS002G018082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00AtanDown ^ 2) 3 q11EdgeS002G018082F00AtanP3 q11EdgeS002G018082F00AtanP4 q11EdgeS002G018082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37586865754b08e1 : q11EdgeS002G018082F00AtanP5 = N3.frac (1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanP5_exact : (q11EdgeS002G018082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G018082F00AtanP5 = N3.frac (1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_37586865754b08e1
  have hBridge2 : q11EdgeS002G018082F00AtanP4 = N3.frac (20265282824218213454409794449292395011452854146942378660566934773561404770920001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cb3803cb081dd5d3
  have hBridge3 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge10 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20265282824218213454409794449292395011452854146942378660566934773561404770920001 : Int) * (67094692571842730001 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F00AtanP4 * (q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F00AtanP4 * (q11EdgeS002G018082F00AtanDown ^ 2)) = q11EdgeS002G018082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00AtanDown ^ 2) 4 q11EdgeS002G018082F00AtanP4 q11EdgeS002G018082F00AtanP5 q11EdgeS002G018082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_74a8fb2615bd3536 : q11EdgeS002G018082F00AtanP6 = N3.frac (91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanP6_exact : (q11EdgeS002G018082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G018082F00AtanP6 = N3.frac (91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_74a8fb2615bd3536
  have hBridge2 : q11EdgeS002G018082F00AtanP5 = N3.frac (1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_37586865754b08e1
  have hBridge3 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8191134999 : Int) * (8191134999 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67094692571842730001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F00AtanDown ^ 2) = (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanDown) := pow_two q11EdgeS002G018082F00AtanDown
  have hBridge10 : (q11EdgeS002G018082F00AtanDown ^ 2) = N3.frac (67094692571842730001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1359692920972365826957199780675228471312385247546895414668914854115473903498060485346171388213650001 : Int) * (67094692571842730001 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F00AtanP5 * (q11EdgeS002G018082F00AtanDown ^ 2)) = N3.frac (91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F00AtanP5 * (q11EdgeS002G018082F00AtanDown ^ 2)) = q11EdgeS002G018082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F00AtanDown ^ 2) 5 q11EdgeS002G018082F00AtanP5 q11EdgeS002G018082F00AtanP6 q11EdgeS002G018082F00AtanP5_exact hBridge19
def q11EdgeS002G018082F00AtanSeries : QI := ⟨((1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Rat) / (5005 * 2 ^ 481)), ((1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G018082F00AtanShifted : QI := ⟨((1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Rat) / (5005 * 2 ^ 481)), ((1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G018082F00AtanPositive : QI := ⟨((900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821 : Rat) / (95462799072265625 * 2 ^ 481)), ((900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G018082F00AtanValue : QI := ⟨((1661657166887 : Rat) / 1099511627776), ((1661657166889 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_95d6a74bd5389ab7 : q11EdgeS002G018082F00AtanSeries.lo = N3.frac (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8cb5aa3908e06c8 : q11EdgeS002G018082F00AtanSeries.hi = N3.frac (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanSeries_exact : atser q11EdgeS002G018082F00AtanRatio = q11EdgeS002G018082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082F00AtanRatio q11EdgeS002G018082F00AtanDown q11EdgeS002G018082F00AtanUp q11EdgeS002G018082F00AtanH0 q11EdgeS002G018082F00AtanP6 q11EdgeS002G018082F00AtanSeries
    q11EdgeS002G018082F00AtanDown_exact q11EdgeS002G018082F00AtanUp_exact q11EdgeS002G018082F00AtanH0_exact q11EdgeS002G018082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F00AtanDown = N3.frac (8191134999) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G018082F00AtanUp = N3.frac (65529079993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082F00AtanH0 = N3.frac (924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_42f13b694b038847
  have hBridge7 : q11EdgeS002G018082F00AtanP6 = N3.frac (91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_74a8fb2615bd3536
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8191134999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8191134999 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8191134999 : Int) * (924795516406116321051396633582568328691335336112446017196332021597022867744552102212440704191572599904253533032173 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (7575124921352418095029215443168954193452532739676085170955031076527797886185748916011348385315796323925155163389234853322827 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanH0) = N3.frac (7575124921352418095029215443168954193452532739676085170955031076527797886185748916011348385315796323925155163389234853322827) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8191134999 : Int) * (91228178524751737562890238433757087876016416159178994643677986307403865718853337935874814220384979182224303224556380001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (747262326009114145337453195630202625565556639100000218131464287728418577317595870514518608443218302233403888811052320474934754999 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanP6) = N3.frac (747262326009114145337453195630202625565556639100000218131464287728418577317595870514518608443218302233403888811052320474934754999) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (747262326009114145337453195630202625565556639100000218131464287728418577317595870514518608443218302233403888811052320474934754999 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (747262326009114145337453195630202625565556639100000218131464287728418577317595870514518608443218302233403888811052320474934754999 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanP6) / (13 : Rat)) = N3.frac (747262326009114145337453195630202625565556639100000218131464287728418577317595870514518608443218302233403888811052320474934754999) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7575124921352418095029215443168954193452532739676085170955031076527797886185748916011348385315796323925155163389234853322827 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (747262326009114145337453195630202625565556639100000218131464287728418577317595870514518608443218302233403888811052320474934754999 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanH0) - ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanP6) / (13 : Rat))) = N3.frac (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7575124921352418095029215443168954193452532739676085170955031076527797886185748916011348385315796323925155163389234853322827 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (747262326009114145337453195630202625565556639100000218131464287728418577317595870514518608443218302233403888811052320474934754999 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1860170833671551543232218699161050906090236912632306486688918907291798967955013975372870894614850750412769689104795027368238853731424088158552281399 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanH0) + ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanP6) / (13 : Rat))) = N3.frac (1860170833671551543232218699161050906090236912632306486688918907291798967955013975372870894614850750412769689104795027368238853731424088158552281399) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65529079993 : Int) * 137438953472 - (8191134999 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G018082F00AtanUp - q11EdgeS002G018082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1860170833671551543232218699161050906090236912632306486688918907291798967955013975372870894614850750412769689104795027368238853731424088158552281399 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanH0) + ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F00AtanUp - q11EdgeS002G018082F00AtanDown)) = N3.frac (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082F00AtanSeries.lo = N3.frac (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95d6a74bd5389ab7
  have hBridge52 : q11EdgeS002G018082F00AtanSeries.hi = N3.frac (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8cb5aa3908e06c8
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanH0) - ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanP6) / (13 : Rat))) = q11EdgeS002G018082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanH0) + ((q11EdgeS002G018082F00AtanDown * q11EdgeS002G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F00AtanUp - q11EdgeS002G018082F00AtanDown)) = q11EdgeS002G018082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_56b2093d661037b4 : q11EdgeS002G018082F00AtanShifted.lo = N3.frac (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_728725e6d9e2dbe0 : q11EdgeS002G018082F00AtanShifted.hi = N3.frac (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanShifted_exact : atanS q11EdgeS002G018082F00AtanReduced = q11EdgeS002G018082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082F00AtanReduced q11EdgeS002G018082F00AtanRatio q11EdgeS002G018082F00AtanIndex q11EdgeS002G018082F00AtanSeries q11EdgeS002G018082F00AtanShifted
    q11EdgeS002G018082F00AtanIndex_exact q11EdgeS002G018082F00AtanRatio_exact q11EdgeS002G018082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F00AtanSeries.lo = N3.frac (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95d6a74bd5389ab7
  have hBridge5 : q11EdgeS002G018082F00AtanSeries.hi = N3.frac (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8cb5aa3908e06c8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082F00AtanSeries.lo) = N3.frac (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082F00AtanSeries.hi) = N3.frac (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082F00AtanShifted.lo = N3.frac (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_56b2093d661037b4
  have hBridge17 : q11EdgeS002G018082F00AtanShifted.hi = N3.frac (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_728725e6d9e2dbe0
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082F00AtanSeries.lo) = q11EdgeS002G018082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082F00AtanSeries.hi) = q11EdgeS002G018082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_11014fc4935d2159 : q11EdgeS002G018082F00AtanPositive.lo = N3.frac (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95377c043d69acca : q11EdgeS002G018082F00AtanPositive.hi = N3.frac (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F00AtanPositive_exact : atanP q11EdgeS002G018082F00AtanMagnitude = q11EdgeS002G018082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082F00AtanMagnitude q11EdgeS002G018082F00AtanReduced q11EdgeS002G018082F00AtanShifted q11EdgeS002G018082F00AtanPositive
    q11EdgeS002G018082F00AtanReduced_exact q11EdgeS002G018082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F00AtanMagnitude = N3.frac (75739690999127599607) (4513960693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt7 : (1 : Int) * 4513960693750000000 < (75739690999127599607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71225730305377599606 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082F00AtanShifted.lo = N3.frac (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_56b2093d661037b4
  have hBridge24 : q11EdgeS002G018082F00AtanShifted.hi = N3.frac (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_728725e6d9e2dbe0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1860170833699972073037683640467295950297107714932618791456419117383274424571413191286992430601160017669194584773792030654483871079528312230046159159 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F00AtanShifted.hi) = N3.frac (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1860170833671550967840227672143158996251276277376284801210306800291631006727512424490566360066030454233441187826702307647244469221137322458790932169 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F00AtanShifted.lo) = N3.frac (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082F00AtanPositive.lo = N3.frac (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11014fc4935d2159
  have hBridge46 : q11EdgeS002G018082F00AtanPositive.hi = N3.frac (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95377c043d69acca
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F00AtanShifted.hi) = q11EdgeS002G018082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F00AtanShifted.lo) = q11EdgeS002G018082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082F00AtanValue_exact : atanI q11EdgeS002G018082F00AtanArgument = q11EdgeS002G018082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082F00AtanArgument q11EdgeS002G018082F00AtanMagnitude q11EdgeS002G018082F00AtanPositive q11EdgeS002G018082F00AtanValue
    q11EdgeS002G018082F00AtanMagnitude_exact q11EdgeS002G018082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F00AtanArgument = N3.frac (75739690999127599607) (4513960693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt7 : (0 : Int) * 4513960693750000000 ≤ (75739690999127599607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75739690999127599607 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F00AtanPositive.lo = N3.frac (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11014fc4935d2159
  have hBridge10 : q11EdgeS002G018082F00AtanPositive.hi = N3.frac (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95377c043d69acca
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1661657166887 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 425509951009500663230487933226167135535443270728152505731674354984127914394724123392961930184342592930154393472218156946067735191182074798214548599329765873156096 rfl
  have hInt13 : (900748768577512846304350534831586530088477747196722622136447557935326249847436551794432336827932824092782329073579983776824478491683303405236639379726472678702821 : Int) * 1099511627776 < ((1661657166887 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 170511758216403462672256136259108032321602234949573500205905012955820570132593950974642594269117235090129640885334949270046962008633212523180651400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G018082F00AtanPositive.lo) = N3.frac (1661657166887) 1099511627776 := root129_rdn_cert (1661657166887 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1661657166889 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 425522021130812324660786490135329763544233919545434568016944611498675898218221245975316977353207206471931488263483882402924478879267679204575427045711621990121471 rfl
  have hInt17 : (900748768578054935868744522168078159979424714873028048998188235847695505370057736575042915862033525095337694014326624862712172655215892197029936158839257611403547 : Int) * 1099511627776 ≤ (1661657166889 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170499688095091801241957579349945404312811586132291437920634756441272586309096828392287547100252621548352546094069223813190218320547608116819772954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G018082F00AtanPositive.hi) = N3.frac (1661657166889) 1099511627776 := root129_rup_cert (1661657166889 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082F00AtanValue.lo = N3.frac (1661657166887) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082F00AtanValue.hi = N3.frac (1661657166889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661657166887 : Int) * 1099511627776 = (1661657166887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082F00AtanPositive.lo) = q11EdgeS002G018082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661657166889 : Int) * 1099511627776 = (1661657166889 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082F00AtanPositive.hi) = q11EdgeS002G018082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082F00 : EV := ⟨⟨((122202981535 : Rat) / 274877906944), ((3818843173 : Rat) / 8589934592)⟩, ⟨((2339022612493 : Rat) / 2199023255552), ((2339022612495 : Rat) / 2199023255552)⟩, ⟨((1661657166887 : Rat) / 1099511627776), ((1661657166889 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082F00AtU_exact : edge q11EdgeS002G018082F00U q11EdgeS002G018082Y = q11EdgeS002G018082F00 := by
  refine q11Edge082_exact q11EdgeS002G018082F00U q11EdgeS002G018082Y q11EdgeS002G018082F00LogArgument q11EdgeS002G018082F00AtanArgument q11EdgeS002G018082F00LogValue q11EdgeS002G018082F00AtanValue q11EdgeS002G018082F00
    q11EdgeS002G018082F00LogArgument_exact q11EdgeS002G018082F00AtanArgument_exact q11EdgeS002G018082F00LogValue_exact q11EdgeS002G018082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F00U = N3.frac (227219072997382798821) (78572607196634645000) := rfl
  have hBridge5 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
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
  have hInt17 : 0 < (78572607196634645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78572607196634644999 rfl
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (227219072997382798821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227219072997382798821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082F00LogValue.lo = N3.frac (2339022612493) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G018082F00LogValue.hi = N3.frac (2339022612495) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2339022612493 : Int) * (2199023255552 : Int) = (2339022612493 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.lo) = N3.frac (2339022612493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2339022612495 : Int) * (2199023255552 : Int) = (2339022612495 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.hi) = N3.frac (2339022612495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082F00AtanValue.lo = N3.frac (1661657166887) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082F00AtanValue.hi = N3.frac (1661657166889) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2339022612493 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (139999356941 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.lo) - (1 : Rat)) = N3.frac (139999356941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227219072997382798821 : Int) * (139999356941 : Int) * (172782990474752021266211799040000 : Int) = (31810524104363729210954772966561 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.lo) - (1 : Rat))) = N3.frac (31810524104363729210954772966561) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1661657166887 : Int) * (1079893690467200132913823744 : Int) = (281274567668096326794609375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082F00AtanValue.lo) = N3.frac (281274567668096326794609375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31810524104363729210954772966561 : Int) * 1079893690467200132913823744 + (281274567668096326794609375 : Int) * 172782990474752021266211799040000) * (172782990474752021266211799040000 : Int) = (76814454931259141498092272966561 : Int) * 172782990474752021266211799040000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F00AtanValue.lo)) = N3.frac (76814454931259141498092272966561) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2339022612495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (139999356943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.hi) - (1 : Rat)) = N3.frac (139999356943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227219072997382798821 : Int) * (139999356943 : Int) * (172782990474752021266211799040000 : Int) = (31810524104818167356949538564203 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.hi) - (1 : Rat))) = N3.frac (31810524104818167356949538564203) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1661657166889 : Int) * (1079893690467200132913823744 : Int) = (281274567668434873846640625 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082F00AtanValue.hi) = N3.frac (281274567668434873846640625) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31810524104818167356949538564203 : Int) * 1079893690467200132913823744 + (281274567668434873846640625 : Int) * 172782990474752021266211799040000) * (172782990474752021266211799040000 : Int) = (76814454931767747172412038564203 : Int) * 172782990474752021266211799040000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F00AtanValue.hi)) = N3.frac (76814454931767747172412038564203) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172782990474752021266211799040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (488811926140 : Int) * 172782990474752021266211799040000 ≤ (76814454931259141498092272966561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2120299852515058174202621198336 rfl
  have hInt80 : (76814454931259141498092272966561 : Int) * 1099511627776 < ((488811926140 : Int)+1) * 172782990474752021266211799040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170662690622236963092009177841663 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F00AtanValue.lo))) = N3.frac (488811926140) 1099511627776 := root129_rdn_cert (488811926140 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172782990474752021266211799040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((488811926144 : Int)-1) * 172782990474752021266211799040000 < (76814454931767747172412038564203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42989181295694588169688111382527 rfl
  have hInt84 : (76814454931767747172412038564203 : Int) * 1099511627776 ≤ (488811926144 : Int) * 172782990474752021266211799040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129793809179057433096523687657472 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F00AtanValue.hi))) = N3.frac (488811926144) 1099511627776 := root129_rup_cert (488811926144 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082F00.g.lo = N3.frac (122202981535) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (488811926140 : Int) * 274877906944 = (122202981535 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F00AtanValue.lo))) = q11EdgeS002G018082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082F00.g.hi = N3.frac (3818843173) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (488811926144 : Int) * 8589934592 = (3818843173 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F00AtanValue.hi))) = q11EdgeS002G018082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082F00.l.lo = N3.frac (2339022612493) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2339022612493 : Int) * 2199023255552 = (2339022612493 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.lo) = q11EdgeS002G018082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082F00.l.hi = N3.frac (2339022612495) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2339022612495 : Int) * 2199023255552 = (2339022612495 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F00LogValue.hi) = q11EdgeS002G018082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082F00.a.lo = N3.frac (1661657166887) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1661657166887 : Int) * 1099511627776 = (1661657166887 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082F00AtanValue.lo = q11EdgeS002G018082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082F00.a.hi = N3.frac (1661657166889) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1661657166889 : Int) * 1099511627776 = (1661657166889 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082F00AtanValue.hi = q11EdgeS002G018082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082F00_exact : edge (q11EdgeS002G018082X + frequencyEdge 0) q11EdgeS002G018082Y = q11EdgeS002G018082F00 := by
  rw [q11EdgeS002G018082F00U_exact]
  exact q11EdgeS002G018082F00AtU_exact

end Li2Lean.P0.Q11Data
end
