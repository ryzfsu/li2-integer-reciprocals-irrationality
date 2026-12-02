/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G031.Coordinates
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
def q11EdgeS000G031082F01U : Rat := ((19535941026877497676549 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082F01LogArgument : Rat := ((381729548106747751947399076570896893424549401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082F01AtanArgument : Rat := ((19535941026877497676549 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082F01U_exact : q11EdgeS000G031082X + frequencyEdge 1 = q11EdgeS000G031082F01U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 2 + (3 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (19535941026877497676549 : Int) * 5002919711718401005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G031082X + frequencyEdge 1) = N3.frac (19535941026877497676549) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082F01U = N3.frac (19535941026877497676549) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19535941026877497676549 : Int) * 5002919711718401005000 = (19535941026877497676549 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X + frequencyEdge 1) = q11EdgeS000G031082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082F01LogArgument_exact : q11EdgeS000G031082F01U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082F01LogArgument := by
  have hBridge1 : q11EdgeS000G031082F01U = N3.frac (19535941026877497676549) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19535941026877497676549 : Int) * (19535941026877497676549 : Int) * (25029205641900528618149519113985010025000000 : Int) = (381652991805635418395796576570896893424549401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082F01U * q11EdgeS000G031082F01U) = N3.frac (381652991805635418395796576570896893424549401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01U ^ 2) = (q11EdgeS000G031082F01U * q11EdgeS000G031082F01U) := pow_two q11EdgeS000G031082F01U
  have hBridge8 : (q11EdgeS000G031082F01U ^ 2) = N3.frac (381652991805635418395796576570896893424549401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381652991805635418395796576570896893424549401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (381729548106747751947399076570896893424549401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082F01U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (381729548106747751947399076570896893424549401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082F01LogArgument = N3.frac (381729548106747751947399076570896893424549401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381729548106747751947399076570896893424549401 : Int) * 25029205641900528618149519113985010025000000 = (381729548106747751947399076570896893424549401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082F01U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082F01AtanArgument_exact : q11EdgeS000G031082F01U / q11EdgeS000G031082Y = q11EdgeS000G031082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G031082F01U = N3.frac (19535941026877497676549) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19535941026877497676549 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (19535941026877497676549 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082F01U / q11EdgeS000G031082Y) = N3.frac (19535941026877497676549) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082F01AtanArgument = N3.frac (19535941026877497676549) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19535941026877497676549 : Int) * 276688093550000000000 = (19535941026877497676549 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082F01U / q11EdgeS000G031082Y) = q11EdgeS000G031082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082F01LogK : Int := 4
def q11EdgeS000G031082F01LogDown : Rat := ((1048065814627 : Rat) / 1099511627776)
def q11EdgeS000G031082F01LogUp : Rat := ((262016453657 : Rat) / 274877906944)
def q11EdgeS000G031082F01LogY : Rat := ((-51445813149 : Rat) / 2147577442403)
theorem q11EdgeS000G031082F01LogK_exact : logRed q11EdgeS000G031082F01LogArgument = q11EdgeS000G031082F01LogK := by
  have hBridge1 : q11EdgeS000G031082F01LogArgument = N3.frac (381729548106747751947399076570896893424549401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6135631085260080865538396539189515568189399 : Int) * 381729548106747751947399076570896893424549401 + (93576748500764631851753474351857280993435640 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082F01LogArgument.num = (381729548106747751947399076570896893424549401 : Int) ∧ q11EdgeS000G031082F01LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-6135631085260080865538396539189515568189399) (93576748500764631851753474351857280993435640) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381729548106747751947399076570896893424549401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381729548106747751947399076570896893424549401 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381729548106747751947399076570896893424549401 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400467290270408457890392305823760160400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381729548106747751947399076570896893424549401 : Int) * 1 * (400467290270408457890392305823760160400000000 : Int) = (381729548106747751947399076570896893424549401 : Int) * 25029205641900528618149519113985010025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082F01LogArgument / pow2z (4 : Int)) = N3.frac (381729548106747751947399076570896893424549401) (400467290270408457890392305823760160400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400467290270408457890392305823760160400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400467290270408457890392305823760160399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381729548106747751947399076570896893424549401 : Int) * 3 ≤ (4 : Int) * 400467290270408457890392305823760160400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456680516761390575719371993582349961326351797 rfl
  have hBridge42 : (q11EdgeS000G031082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400467290270408457890392305823760160400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400467290270408457890392305823760160399999999 rfl
  have hInt45 : (2 : Int) * 400467290270408457890392305823760160400000000 ≤ (381729548106747751947399076570896893424549401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344254063779426340061412618065170359473648203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G031082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G031082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381729548106747751947399076570896893424549401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G031082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G031082F01LogDown_exact : rdn (q11EdgeS000G031082F01LogArgument / pow2z q11EdgeS000G031082F01LogK) = q11EdgeS000G031082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogArgument = N3.frac (381729548106747751947399076570896893424549401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400467290270408457890392305823760160400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381729548106747751947399076570896893424549401 : Int) * 1 * (400467290270408457890392305823760160400000000 : Int) = (381729548106747751947399076570896893424549401 : Int) * 25029205641900528618149519113985010025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F01LogArgument / pow2z q11EdgeS000G031082F01LogK) = N3.frac (381729548106747751947399076570896893424549401) (400467290270408457890392305823760160400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400467290270408457890392305823760160400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048065814627 : Int) * 400467290270408457890392305823760160400000000 ≤ (381729548106747751947399076570896893424549401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324208222188594730153998755593716762035762176 rfl
  have hInt18 : (381729548106747751947399076570896893424549401 : Int) * 1099511627776 < ((1048065814627 : Int)+1) * 400467290270408457890392305823760160400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76259068081813727736393550230043398364237823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082F01LogArgument / pow2z q11EdgeS000G031082F01LogK)) = N3.frac (1048065814627) 1099511627776 := root129_rdn_cert (1048065814627 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F01LogDown = N3.frac (1048065814627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048065814627 : Int) * 1099511627776 = (1048065814627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082F01LogArgument / pow2z q11EdgeS000G031082F01LogK)) = q11EdgeS000G031082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F01LogUp_exact : rup (q11EdgeS000G031082F01LogArgument / pow2z q11EdgeS000G031082F01LogK) = q11EdgeS000G031082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogArgument = N3.frac (381729548106747751947399076570896893424549401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400467290270408457890392305823760160400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381729548106747751947399076570896893424549401 : Int) * 1 * (400467290270408457890392305823760160400000000 : Int) = (381729548106747751947399076570896893424549401 : Int) * 25029205641900528618149519113985010025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F01LogArgument / pow2z q11EdgeS000G031082F01LogK) = N3.frac (381729548106747751947399076570896893424549401) (400467290270408457890392305823760160400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400467290270408457890392305823760160400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048065814628 : Int)-1) * 400467290270408457890392305823760160400000000 < (381729548106747751947399076570896893424549401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324208222188594730153998755593716762035762175 rfl
  have hInt18 : (381729548106747751947399076570896893424549401 : Int) * 1099511627776 ≤ (1048065814628 : Int) * 400467290270408457890392305823760160400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76259068081813727736393550230043398364237824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082F01LogArgument / pow2z q11EdgeS000G031082F01LogK)) = N3.frac (1048065814628) 1099511627776 := root129_rup_cert (1048065814628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F01LogUp = N3.frac (262016453657) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048065814628 : Int) * 274877906944 = (262016453657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082F01LogArgument / pow2z q11EdgeS000G031082F01LogK)) = q11EdgeS000G031082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F01LogY_exact : logCoordinate q11EdgeS000G031082F01LogDown = q11EdgeS000G031082F01LogY := by
  have hBridge1 : q11EdgeS000G031082F01LogDown = N3.frac (1048065814627) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048065814627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51445813149 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082F01LogDown - (1 : Rat)) = N3.frac (-51445813149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048065814627 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147577442403 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082F01LogDown + (1 : Rat)) = N3.frac (2147577442403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51445813149 : Int) * 1099511627776 * (2147577442403 : Int) = (-51445813149 : Int) * 1099511627776 * (2147577442403 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082F01LogDown - (1 : Rat)) / (q11EdgeS000G031082F01LogDown + (1 : Rat))) = N3.frac (-51445813149) (2147577442403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082F01LogDown = ((q11EdgeS000G031082F01LogDown - (1 : Rat)) / (q11EdgeS000G031082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082F01LogDown = N3.frac (-51445813149) (2147577442403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt23 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51445813149 : Int) * 2147577442403 = (-51445813149 : Int) * 2147577442403 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082F01LogDown = q11EdgeS000G031082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082F01LogH0 : Rat := ((803585626824462794839644504999810639070197547904451020843618324339199616661410770118410674593405179595891432879614698096959468 : Rat) / 803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865)
def q11EdgeS000G031082F01LogH1 : Rat := ((174261307062624720346786350923332636379541037365289308683312949243892321152854367843298208356120051009 : Rat) / 522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955)
def q11EdgeS000G031082F01LogH2 : Rat := ((7557215133793596209770936515555632458100497502266051927041944288962646957408 : Rat) / 37770586718622131057618393941885335177169015091031361021308395054410526672665)
def q11EdgeS000G031082F01LogH3 : Rat := ((234089485312204775722075901847790329609134557209575 : Rat) / 1637895009142118796994953513636189865602730633084637)
def q11EdgeS000G031082F01LogH4 : Rat := ((50756797627515374998224308 : Rat) / 456596798240702867459026491)
def q11EdgeS000G031082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F01LogP1 : Rat := ((2646671690561821296201 : Rat) / 4612088871118210782414409)
def q11EdgeS000G031082F01LogP2 : Rat := ((7004871037621369139304225668244971777032401 : Rat) / 21271363755092451909025370306963504748087410819281)
def q11EdgeS000G031082F01LogP3 : Rat := ((18539593871308888366113441819215498587330653388000695890995208601 : Rat) / 98105420048369171578229594654247623836802636600081457198203623517949419929)
def q11EdgeS000G031082F01LogP4 : Rat := ((49068218253706676743781677037682021047804083916506619598023147675280148390094203824801 : Rat) / 452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961)
def q11EdgeS000G031082F01LogP5 : Rat := ((129867464158394268883319401957395592089071276553753048398360170599211475967189338510516875565036789730881001 : Rat) / 2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049)
def q11EdgeS000G031082F01LogP6 : Rat := ((343716540913074094359535352107205726948129034172584842486846983850925147814375873402012456134001982889639057588417139939504377201 : Rat) / 9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041)
theorem q11EdgeS000G031082F01LogH6_exact : hsum (q11EdgeS000G031082F01LogY ^ 2) 6 0 = q11EdgeS000G031082F01LogH6 := by
  have hBridge1 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt2 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge6 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge8 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082F01LogH5_exact : hsum (q11EdgeS000G031082F01LogY ^ 2) 5 1 = q11EdgeS000G031082F01LogH5 := by
  have hBridge1 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt2 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge6 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge8 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2646671690561821296201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4612088871118210782414409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH6)) = q11EdgeS000G031082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 5 0 q11EdgeS000G031082F01LogH6 q11EdgeS000G031082F01LogH5 q11EdgeS000G031082F01LogH6_exact hBridge32
theorem q11EdgeS000G031082F01LogH4_exact : hsum (q11EdgeS000G031082F01LogY ^ 2) 4 2 = q11EdgeS000G031082F01LogH4 := by
  have hBridge1 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt2 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge6 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge8 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogH4 = N3.frac (50756797627515374998224308) (456596798240702867459026491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50732977582300318606558499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2646671690561821296201 : Int) * (1 : Int) * (50732977582300318606558499 : Int) = (2646671690561821296201 : Int) * 4612088871118210782414409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH5) = N3.frac (2646671690561821296201) (50732977582300318606558499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50732977582300318606558499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456596798240702867459026491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50732977582300318606558499 + (2646671690561821296201 : Int) * 9) * (456596798240702867459026491 : Int) = (50756797627515374998224308 : Int) * 9 * 50732977582300318606558499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH5)) = N3.frac (50756797627515374998224308) (456596798240702867459026491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456596798240702867459026491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456596798240702867459026491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50756797627515374998224308 : Int) * 456596798240702867459026491 = (50756797627515374998224308 : Int) * 456596798240702867459026491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH5)) = q11EdgeS000G031082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 4 1 q11EdgeS000G031082F01LogH5 q11EdgeS000G031082F01LogH4 q11EdgeS000G031082F01LogH5_exact hBridge32
theorem q11EdgeS000G031082F01LogH3_exact : hsum (q11EdgeS000G031082F01LogY ^ 2) 3 3 = q11EdgeS000G031082F01LogH3 := by
  have hBridge1 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt2 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge6 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge8 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogH3 = N3.frac (234089485312204775722075901847790329609134557209575) (1637895009142118796994953513636189865602730633084637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F01LogH4 = N3.frac (50756797627515374998224308) (456596798240702867459026491) := rfl
  have hInt19 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456596798240702867459026491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233985001306016970999279073376598552228961519012091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2646671690561821296201 : Int) * (50756797627515374998224308 : Int) * (233985001306016970999279073376598552228961519012091 : Int) = (14926286598257817542404067313111054310434028212 : Int) * 4612088871118210782414409 * 456596798240702867459026491 := rfl
  have hBridge23 : ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH4) = N3.frac (14926286598257817542404067313111054310434028212) (233985001306016970999279073376598552228961519012091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233985001306016970999279073376598552228961519012091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1637895009142118796994953513636189865602730633084637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233985001306016970999279073376598552228961519012091 + (14926286598257817542404067313111054310434028212 : Int) * 7) * (1637895009142118796994953513636189865602730633084637 : Int) = (234089485312204775722075901847790329609134557209575 : Int) * 7 * 233985001306016970999279073376598552228961519012091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH4)) = N3.frac (234089485312204775722075901847790329609134557209575) (1637895009142118796994953513636189865602730633084637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1637895009142118796994953513636189865602730633084637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1637895009142118796994953513636189865602730633084637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234089485312204775722075901847790329609134557209575 : Int) * 1637895009142118796994953513636189865602730633084637 = (234089485312204775722075901847790329609134557209575 : Int) * 1637895009142118796994953513636189865602730633084637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH4)) = q11EdgeS000G031082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 3 2 q11EdgeS000G031082F01LogH4 q11EdgeS000G031082F01LogH3 q11EdgeS000G031082F01LogH4_exact hBridge32
theorem q11EdgeS000G031082F01LogH2_exact : hsum (q11EdgeS000G031082F01LogY ^ 2) 2 4 = q11EdgeS000G031082F01LogH2 := by
  have hBridge1 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt2 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge6 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge8 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogH2 = N3.frac (7557215133793596209770936515555632458100497502266051927041944288962646957408) (37770586718622131057618393941885335177169015091031361021308395054410526672665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F01LogH3 = N3.frac (234089485312204775722075901847790329609134557209575) (1637895009142118796994953513636189865602730633084637) := rfl
  have hInt19 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1637895009142118796994953513636189865602730633084637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7554117343724426211523678788377067035433803018206272204261679010882105334533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2646671690561821296201 : Int) * (234089485312204775722075901847790329609134557209575 : Int) * (7554117343724426211523678788377067035433803018206272204261679010882105334533 : Int) = (619558013833999649451545435713084533338896811955944556053055616108324575 : Int) * 4612088871118210782414409 * 1637895009142118796994953513636189865602730633084637 := rfl
  have hBridge23 : ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH3) = N3.frac (619558013833999649451545435713084533338896811955944556053055616108324575) (7554117343724426211523678788377067035433803018206272204261679010882105334533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7554117343724426211523678788377067035433803018206272204261679010882105334533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37770586718622131057618393941885335177169015091031361021308395054410526672665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7554117343724426211523678788377067035433803018206272204261679010882105334533 + (619558013833999649451545435713084533338896811955944556053055616108324575 : Int) * 5) * (37770586718622131057618393941885335177169015091031361021308395054410526672665 : Int) = (7557215133793596209770936515555632458100497502266051927041944288962646957408 : Int) * 5 * 7554117343724426211523678788377067035433803018206272204261679010882105334533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH3)) = N3.frac (7557215133793596209770936515555632458100497502266051927041944288962646957408) (37770586718622131057618393941885335177169015091031361021308395054410526672665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37770586718622131057618393941885335177169015091031361021308395054410526672665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37770586718622131057618393941885335177169015091031361021308395054410526672665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7557215133793596209770936515555632458100497502266051927041944288962646957408 : Int) * 37770586718622131057618393941885335177169015091031361021308395054410526672665 = (7557215133793596209770936515555632458100497502266051927041944288962646957408 : Int) * 37770586718622131057618393941885335177169015091031361021308395054410526672665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH3)) = q11EdgeS000G031082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 2 3 q11EdgeS000G031082F01LogH3 q11EdgeS000G031082F01LogH2 q11EdgeS000G031082F01LogH3_exact hBridge32
theorem q11EdgeS000G031082F01LogH1_exact : hsum (q11EdgeS000G031082F01LogY ^ 2) 1 5 = q11EdgeS000G031082F01LogH1 := by
  have hBridge1 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt2 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge6 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge8 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogH1 = N3.frac (174261307062624720346786350923332636379541037365289308683312949243892321152854367843298208356120051009) (522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F01LogH2 = N3.frac (7557215133793596209770936515555632458100497502266051927041944288962646957408) (37770586718622131057618393941885335177169015091031361021308395054410526672665) := rfl
  have hInt19 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37770586718622131057618393941885335177169015091031361021308395054410526672665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174201302660562429713404861610568211243636936828064809763875695437030628864273098004325799621922429985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2646671690561821296201 : Int) * (7557215133793596209770936515555632458100497502266051927041944288962646957408 : Int) * (174201302660562429713404861610568211243636936828064809763875695437030628864273098004325799621922429985 : Int) = (20001467354096877793829770921475045301366845741499639812417935620564096193756612990802911399207008 : Int) * 4612088871118210782414409 * 37770586718622131057618393941885335177169015091031361021308395054410526672665 := rfl
  have hBridge23 : ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH2) = N3.frac (20001467354096877793829770921475045301366845741499639812417935620564096193756612990802911399207008) (174201302660562429713404861610568211243636936828064809763875695437030628864273098004325799621922429985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174201302660562429713404861610568211243636936828064809763875695437030628864273098004325799621922429985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174201302660562429713404861610568211243636936828064809763875695437030628864273098004325799621922429985 + (20001467354096877793829770921475045301366845741499639812417935620564096193756612990802911399207008 : Int) * 3) * (522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955 : Int) = (174261307062624720346786350923332636379541037365289308683312949243892321152854367843298208356120051009 : Int) * 3 * 174201302660562429713404861610568211243636936828064809763875695437030628864273098004325799621922429985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH2)) = N3.frac (174261307062624720346786350923332636379541037365289308683312949243892321152854367843298208356120051009) (522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174261307062624720346786350923332636379541037365289308683312949243892321152854367843298208356120051009 : Int) * 522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955 = (174261307062624720346786350923332636379541037365289308683312949243892321152854367843298208356120051009 : Int) * 522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH2)) = q11EdgeS000G031082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 1 4 q11EdgeS000G031082F01LogH2 q11EdgeS000G031082F01LogH1 q11EdgeS000G031082F01LogH2_exact hBridge32
theorem q11EdgeS000G031082F01LogH0_exact : hsum (q11EdgeS000G031082F01LogY ^ 2) 0 6 = q11EdgeS000G031082F01LogH0 := by
  have hBridge1 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt2 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge6 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge8 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F01LogH0 = N3.frac (803585626824462794839644504999810639070197547904451020843618324339199616661410770118410674593405179595891432879614698096959468) (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F01LogH1 = N3.frac (174261307062624720346786350923332636379541037365289308683312949243892321152854367843298208356120051009) (522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955) := rfl
  have hInt19 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2646671690561821296201 : Int) * (174261307062624720346786350923332636379541037365289308683312949243892321152854367843298208356120051009 : Int) * (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 : Int) = (153737489387649872615870237911215498353118984577794585120611523834680932522259841605423645292190209838830857226347539305603 : Int) * 4612088871118210782414409 * 522603907981687289140214584831704633730910810484194429291627086311091886592819294012977398865767289955 := rfl
  have hBridge23 : ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH1) = N3.frac (153737489387649872615870237911215498353118984577794585120611523834680932522259841605423645292190209838830857226347539305603) (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 + (153737489387649872615870237911215498353118984577794585120611523834680932522259841605423645292190209838830857226347539305603 : Int) * 1) * (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 : Int) = (803585626824462794839644504999810639070197547904451020843618324339199616661410770118410674593405179595891432879614698096959468 : Int) * 1 * 803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH1)) = N3.frac (803585626824462794839644504999810639070197547904451020843618324339199616661410770118410674593405179595891432879614698096959468) (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (803585626824462794839644504999810639070197547904451020843618324339199616661410770118410674593405179595891432879614698096959468 : Int) * 803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 = (803585626824462794839644504999810639070197547904451020843618324339199616661410770118410674593405179595891432879614698096959468 : Int) * 803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F01LogY ^ 2) * q11EdgeS000G031082F01LogH1)) = q11EdgeS000G031082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 0 5 q11EdgeS000G031082F01LogH1 q11EdgeS000G031082F01LogH0 q11EdgeS000G031082F01LogH1_exact hBridge32
theorem q11EdgeS000G031082F01LogP0_exact : (q11EdgeS000G031082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F01LogP0 := by
  have hBridge1 : q11EdgeS000G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082F01LogP1_exact : (q11EdgeS000G031082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F01LogP1 := by
  have hBridge1 : q11EdgeS000G031082F01LogP1 = N3.frac (2646671690561821296201) (4612088871118210782414409) := rfl
  have hBridge2 : q11EdgeS000G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt4 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge8 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge10 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2646671690561821296201 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 1 * 4612088871118210782414409 := rfl
  have hBridge15 : (q11EdgeS000G031082F01LogP0 * (q11EdgeS000G031082F01LogY ^ 2)) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2646671690561821296201 : Int) * 4612088871118210782414409 = (2646671690561821296201 : Int) * 4612088871118210782414409 := rfl
  have hBridge19 : (q11EdgeS000G031082F01LogP0 * (q11EdgeS000G031082F01LogY ^ 2)) = q11EdgeS000G031082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 0 q11EdgeS000G031082F01LogP0 q11EdgeS000G031082F01LogP1 q11EdgeS000G031082F01LogP0_exact hBridge19
theorem q11EdgeS000G031082F01LogP2_exact : (q11EdgeS000G031082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F01LogP2 := by
  have hBridge1 : q11EdgeS000G031082F01LogP2 = N3.frac (7004871037621369139304225668244971777032401) (21271363755092451909025370306963504748087410819281) := rfl
  have hBridge2 : q11EdgeS000G031082F01LogP1 = N3.frac (2646671690561821296201) (4612088871118210782414409) := rfl
  have hBridge3 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt4 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge8 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge10 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge9.trans hBridge8
  have hInt11 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21271363755092451909025370306963504748087410819281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2646671690561821296201 : Int) * (2646671690561821296201 : Int) * (21271363755092451909025370306963504748087410819281 : Int) = (7004871037621369139304225668244971777032401 : Int) * 4612088871118210782414409 * 4612088871118210782414409 := rfl
  have hBridge15 : (q11EdgeS000G031082F01LogP1 * (q11EdgeS000G031082F01LogY ^ 2)) = N3.frac (7004871037621369139304225668244971777032401) (21271363755092451909025370306963504748087410819281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21271363755092451909025370306963504748087410819281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21271363755092451909025370306963504748087410819281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7004871037621369139304225668244971777032401 : Int) * 21271363755092451909025370306963504748087410819281 = (7004871037621369139304225668244971777032401 : Int) * 21271363755092451909025370306963504748087410819281 := rfl
  have hBridge19 : (q11EdgeS000G031082F01LogP1 * (q11EdgeS000G031082F01LogY ^ 2)) = q11EdgeS000G031082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 1 q11EdgeS000G031082F01LogP1 q11EdgeS000G031082F01LogP2 q11EdgeS000G031082F01LogP1_exact hBridge19
theorem q11EdgeS000G031082F01LogP3_exact : (q11EdgeS000G031082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F01LogP3 := by
  have hBridge1 : q11EdgeS000G031082F01LogP3 = N3.frac (18539593871308888366113441819215498587330653388000695890995208601) (98105420048369171578229594654247623836802636600081457198203623517949419929) := rfl
  have hBridge2 : q11EdgeS000G031082F01LogP2 = N3.frac (7004871037621369139304225668244971777032401) (21271363755092451909025370306963504748087410819281) := rfl
  have hBridge3 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt4 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge8 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge10 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge9.trans hBridge8
  have hInt11 : (21271363755092451909025370306963504748087410819281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98105420048369171578229594654247623836802636600081457198203623517949419929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7004871037621369139304225668244971777032401 : Int) * (2646671690561821296201 : Int) * (98105420048369171578229594654247623836802636600081457198203623517949419929 : Int) = (18539593871308888366113441819215498587330653388000695890995208601 : Int) * 21271363755092451909025370306963504748087410819281 * 4612088871118210782414409 := rfl
  have hBridge15 : (q11EdgeS000G031082F01LogP2 * (q11EdgeS000G031082F01LogY ^ 2)) = N3.frac (18539593871308888366113441819215498587330653388000695890995208601) (98105420048369171578229594654247623836802636600081457198203623517949419929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98105420048369171578229594654247623836802636600081457198203623517949419929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98105420048369171578229594654247623836802636600081457198203623517949419929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18539593871308888366113441819215498587330653388000695890995208601 : Int) * 98105420048369171578229594654247623836802636600081457198203623517949419929 = (18539593871308888366113441819215498587330653388000695890995208601 : Int) * 98105420048369171578229594654247623836802636600081457198203623517949419929 := rfl
  have hBridge19 : (q11EdgeS000G031082F01LogP2 * (q11EdgeS000G031082F01LogY ^ 2)) = q11EdgeS000G031082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 2 q11EdgeS000G031082F01LogP2 q11EdgeS000G031082F01LogP3 q11EdgeS000G031082F01LogP2_exact hBridge19
theorem q11EdgeS000G031082F01LogP4_exact : (q11EdgeS000G031082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F01LogP4 := by
  have hBridge1 : q11EdgeS000G031082F01LogP4 = N3.frac (49068218253706676743781677037682021047804083916506619598023147675280148390094203824801) (452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961) := rfl
  have hBridge2 : q11EdgeS000G031082F01LogP3 = N3.frac (18539593871308888366113441819215498587330653388000695890995208601) (98105420048369171578229594654247623836802636600081457198203623517949419929) := rfl
  have hBridge3 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt4 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge8 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge10 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge9.trans hBridge8
  have hInt11 : (98105420048369171578229594654247623836802636600081457198203623517949419929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18539593871308888366113441819215498587330653388000695890995208601 : Int) * (2646671690561821296201 : Int) * (452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961 : Int) = (49068218253706676743781677037682021047804083916506619598023147675280148390094203824801 : Int) * 98105420048369171578229594654247623836802636600081457198203623517949419929 * 4612088871118210782414409 := rfl
  have hBridge15 : (q11EdgeS000G031082F01LogP3 * (q11EdgeS000G031082F01LogY ^ 2)) = N3.frac (49068218253706676743781677037682021047804083916506619598023147675280148390094203824801) (452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49068218253706676743781677037682021047804083916506619598023147675280148390094203824801 : Int) * 452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961 = (49068218253706676743781677037682021047804083916506619598023147675280148390094203824801 : Int) * 452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961 := rfl
  have hBridge19 : (q11EdgeS000G031082F01LogP3 * (q11EdgeS000G031082F01LogY ^ 2)) = q11EdgeS000G031082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 3 q11EdgeS000G031082F01LogP3 q11EdgeS000G031082F01LogP4 q11EdgeS000G031082F01LogP3_exact hBridge19
theorem q11EdgeS000G031082F01LogP5_exact : (q11EdgeS000G031082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F01LogP5 := by
  have hBridge1 : q11EdgeS000G031082F01LogP5 = N3.frac (129867464158394268883319401957395592089071276553753048398360170599211475967189338510516875565036789730881001) (2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049) := rfl
  have hBridge2 : q11EdgeS000G031082F01LogP4 = N3.frac (49068218253706676743781677037682021047804083916506619598023147675280148390094203824801) (452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961) := rfl
  have hBridge3 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt4 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge8 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge10 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge9.trans hBridge8
  have hInt11 : (452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49068218253706676743781677037682021047804083916506619598023147675280148390094203824801 : Int) * (2646671690561821296201 : Int) * (2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049 : Int) = (129867464158394268883319401957395592089071276553753048398360170599211475967189338510516875565036789730881001 : Int) * 452470916001460856398454186001475873360095939813155350036040767368910724322787267543703375641356961 * 4612088871118210782414409 := rfl
  have hBridge15 : (q11EdgeS000G031082F01LogP4 * (q11EdgeS000G031082F01LogY ^ 2)) = N3.frac (129867464158394268883319401957395592089071276553753048398360170599211475967189338510516875565036789730881001) (2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129867464158394268883319401957395592089071276553753048398360170599211475967189338510516875565036789730881001 : Int) * 2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049 = (129867464158394268883319401957395592089071276553753048398360170599211475967189338510516875565036789730881001 : Int) * 2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049 := rfl
  have hBridge19 : (q11EdgeS000G031082F01LogP4 * (q11EdgeS000G031082F01LogY ^ 2)) = q11EdgeS000G031082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 4 q11EdgeS000G031082F01LogP4 q11EdgeS000G031082F01LogP5 q11EdgeS000G031082F01LogP4_exact hBridge19
theorem q11EdgeS000G031082F01LogP6_exact : (q11EdgeS000G031082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F01LogP6 := by
  have hBridge1 : q11EdgeS000G031082F01LogP6 = N3.frac (343716540913074094359535352107205726948129034172584842486846983850925147814375873402012456134001982889639057588417139939504377201) (9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041) := rfl
  have hBridge2 : q11EdgeS000G031082F01LogP5 = N3.frac (129867464158394268883319401957395592089071276553753048398360170599211475967189338510516875565036789730881001) (2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049) := rfl
  have hBridge3 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hInt4 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge8 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge10 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge9.trans hBridge8
  have hInt11 : (2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129867464158394268883319401957395592089071276553753048398360170599211475967189338510516875565036789730881001 : Int) * (2646671690561821296201 : Int) * (9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041 : Int) = (343716540913074094359535352107205726948129034172584842486846983850925147814375873402012456134001982889639057588417139939504377201 : Int) * 2086836076195000376537736713667271230056738776415255133138955098221727105789320805913779872592501271132604161097112598851049 * 4612088871118210782414409 := rfl
  have hBridge15 : (q11EdgeS000G031082F01LogP5 * (q11EdgeS000G031082F01LogY ^ 2)) = N3.frac (343716540913074094359535352107205726948129034172584842486846983850925147814375873402012456134001982889639057588417139939504377201) (9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (343716540913074094359535352107205726948129034172584842486846983850925147814375873402012456134001982889639057588417139939504377201 : Int) * 9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041 = (343716540913074094359535352107205726948129034172584842486846983850925147814375873402012456134001982889639057588417139939504377201 : Int) * 9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041 := rfl
  have hBridge19 : (q11EdgeS000G031082F01LogP5 * (q11EdgeS000G031082F01LogY ^ 2)) = q11EdgeS000G031082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01LogY ^ 2) 5 q11EdgeS000G031082F01LogP5 q11EdgeS000G031082F01LogP6 q11EdgeS000G031082F01LogP5_exact hBridge19
def q11EdgeS000G031082F01LogPositive : QI := ⟨((1497902623623 : Rat) / 549755813888), ((187237827953 : Rat) / 68719476736)⟩
theorem q11EdgeS000G031082F01LogPositive_exact : logPos q11EdgeS000G031082F01LogArgument q11EdgeS000G031082F01LogK = q11EdgeS000G031082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082F01LogArgument q11EdgeS000G031082F01LogK q11EdgeS000G031082F01LogDown q11EdgeS000G031082F01LogUp q11EdgeS000G031082F01LogY q11EdgeS000G031082F01LogH0 q11EdgeS000G031082F01LogP6 q11EdgeS000G031082F01LogPositive
    q11EdgeS000G031082F01LogDown_exact q11EdgeS000G031082F01LogUp_exact q11EdgeS000G031082F01LogY_exact q11EdgeS000G031082F01LogH0_exact q11EdgeS000G031082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F01LogDown = N3.frac (1048065814627) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082F01LogUp = N3.frac (262016453657) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G031082F01LogY = N3.frac (-51445813149) (2147577442403) := rfl
  have hBridge7 : q11EdgeS000G031082F01LogH0 = N3.frac (803585626824462794839644504999810639070197547904451020843618324339199616661410770118410674593405179595891432879614698096959468) (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865) := rfl
  have hBridge8 : q11EdgeS000G031082F01LogP6 = N3.frac (343716540913074094359535352107205726948129034172584842486846983850925147814375873402012456134001982889639057588417139939504377201) (9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048065814627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048065814626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147577442403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147577442402 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51445813149 : Int) * 1 < (0 : Int) * 2147577442403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51445813148 rfl
  have hBridge16 : q11EdgeS000G031082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082F01LogY) = N3.frac (51445813149) (2147577442403) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51445813149) (2147577442403))
  have hInt18 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51445813149 : Int) * (803585626824462794839644504999810639070197547904451020843618324339199616661410770118410674593405179595891432879614698096959468 : Int) * (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 : Int) = (-41341116006833355165622672621804854417987662144010363723743092663026942374975365678247948169979364417139017984014532769410222675754444732 : Int) * 2147577442403 * 803431889335075144967028634761899423571844428919873226258497712815364935728888510276805250948112989386052602022388350557653865 := rfl
  have hBridge22 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0) = N3.frac (-41341116006833355165622672621804854417987662144010363723743092663026942374975365678247948169979364417139017984014532769410222675754444732) (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-41341116006833355165622672621804854417987662144010363723743092663026942374975365678247948169979364417139017984014532769410222675754444732 : Int) * (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 : Int) = (-82682232013666710331245345243609708835975324288020727447486185326053884749950731356495896339958728834278035968029065538820445351508889464 : Int) * 1 * 1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) = N3.frac (-82682232013666710331245345243609708835975324288020727447486185326053884749950731356495896339958728834278035968029065538820445351508889464) (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20669731576396293454583464455825610087554759686124457296720181472704694554947934430706027366872665491173991555397700469333181100682495679643649993810456698233523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51445813149 : Int) * (343716540913074094359535352107205726948129034172584842486846983850925147814375873402012456134001982889639057588417139939504377201 : Int) * (20669731576396293454583464455825610087554759686124457296720181472704694554947934430706027366872665491173991555397700469333181100682495679643649993810456698233523 : Int) = (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949 : Int) * 2147577442403 * 9624673442866955787808131239133649457556510762944204672482151630690478936302624573468615183826657819816980762462049190243345495624007138787582365041 := rfl
  have hBridge32 : ((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) = N3.frac (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949) (20669731576396293454583464455825610087554759686124457296720181472704694554947934430706027366872665491173991555397700469333181100682495679643649993810456698233523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147577442403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51445813149 : Int) * (-51445813149 : Int) * (4612088871118210782414409 : Int) = (2646671690561821296201 : Int) * 2147577442403 * 2147577442403 := rfl
  have hBridge37 : (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) = N3.frac (2646671690561821296201) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082F01LogY ^ 2) = (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogY) := pow_two q11EdgeS000G031082F01LogY
  have hBridge39 : (q11EdgeS000G031082F01LogY ^ 2) = N3.frac (2646671690561821296201) (4612088871118210782414409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4612088871118210782414409 - (2646671690561821296201 : Int) * 1) * (4612088871118210782414409 : Int) = (4609442199427648961118208 : Int) * 1 * 4612088871118210782414409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2)) = N3.frac (4609442199427648961118208) (4612088871118210782414409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20669731576396293454583464455825610087554759686124457296720181472704694554947934430706027366872665491173991555397700469333181100682495679643649993810456698233523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4612088871118210782414409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20657870141167380302108656386914365991063674970232718317249704456708561479802696529116823645472078404204691898028565919070010673537436975284203433849669210341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4609442199427648961118208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949 : Int) * 4612088871118210782414409 * (20657870141167380302108656386914365991063674970232718317249704456708561479802696529116823645472078404204691898028565919070010673537436975284203433849669210341376 : Int) = (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949 : Int) * 20669731576396293454583464455825610087554759686124457296720181472704694554947934430706027366872665491173991555397700469333181100682495679643649993810456698233523 * (4609442199427648961118208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))) = N3.frac (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949) (20657870141167380302108656386914365991063674970232718317249704456708561479802696529116823645472078404204691898028565919070010673537436975284203433849669210341376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20657870141167380302108656386914365991063674970232718317249704456708561479802696529116823645472078404204691898028565919070010673537436975284203433849669210341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949 : Int) * (10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688 : Int) = (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949 : Int) * 1 * 20657870141167380302108656386914365991063674970232718317249704456708561479802696529116823645472078404204691898028565919070010673537436975284203433849669210341376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2)))) = N3.frac (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949) (10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G031082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G031082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G031082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((262016453657 : Int) * 1099511627776 - (1048065814627 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G031082F01LogUp - q11EdgeS000G031082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048065814627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048065814627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048065814627 : Int) = (1 : Int) * 1099511627776 * (1048065814627 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082F01LogUp - q11EdgeS000G031082F01LogDown) / q11EdgeS000G031082F01LogDown) = N3.frac (1) (1048065814627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-82682232013666710331245345243609708835975324288020727447486185326053884749950731356495896339958728834278035968029065538820445351508889464 : Int) * 10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688 - (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949 : Int) * 1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595) * (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) = (-190559484693331524979773254293680869737700855831965560558661061260399761656076402334167857532745371628778528921496850712207423756429627019444257481790155577020621 : Int) * 1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 * 10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) = N3.frac (-190559484693331524979773254293680869737700855831965560558661061260399761656076402334167857532745371628778528921496850712207423756429627019444257481790155577020621) (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-190559484693331524979773254293680869737700855831965560558661061260399761656076402334167857532745371628778528921496850712207423756429627019444257481790155577020621 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880) * (379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 : Int) = (1033308767103565048736067446775397470906029988630820837662717995183980756370433764612824256033935345875708694791855866857034761750459338655577137512890397052802452703369376869059 : Int) * 3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) + ((q11EdgeS000G031082F01LogK : Rat) * L2.lo)) = N3.frac (1033308767103565048736067446775397470906029988630820837662717995183980756370433764612824256033935345875708694791855866857034761750459338655577137512890397052802452703369376869059) (379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-82682232013666710331245345243609708835975324288020727447486185326053884749950731356495896339958728834278035968029065538820445351508889464 : Int) * 10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688 + (17682776940034623709613050550967229245076160307184635624927926421348915625243586919093611778840424917335866044746158727996727353150261615949 : Int) * 1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595) * (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) = (-190559484693331524966157516049854209481298806907720794039952417823867592224881898989729192501307809701076447851789723525858806901975084798886777419864454132739891 : Int) * 1725432202043230812108105813204424782944741629581145471067220659033046625233732861502194202404869084604761532251263999236228066192847837595 * 10328935070583690151054328193457182995531837485116359158624852228354280739901348264558411822736039202102345949014282959535005336768718487642101716924834605170688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) = N3.frac (-190559484693331524966157516049854209481298806907720794039952417823867592224881898989729192501307809701076447851789723525858806901975084798886777419864454132739891) (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048065814627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-190559484693331524966157516049854209481298806907720794039952417823867592224881898989729192501307809701076447851789723525858806901975084798886777419864454132739891 : Int) * 1048065814627 + (1 : Int) * 3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880) * (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) = (-190559484689537259427986154403168085815777916332238137336351385643924052027422697843554702391277769876912752609785802698007016498707619315266627817778133854662451 : Int) * 3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 * 1048065814627 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) + ((q11EdgeS000G031082F01LogUp - q11EdgeS000G031082F01LogDown) / q11EdgeS000G031082F01LogDown)) = N3.frac (-190559484689537259427986154403168085815777916332238137336351385643924052027422697843554702391277769876912752609785802698007016498707619315266627817778133854662451) (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-190559484689537259427986154403168085815777916332238137336351385643924052027422697843554702391277769876912752609785802698007016498707619315266627817778133854662451 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880) * (379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 : Int) = (1033308767103926898098220849094276757362571679926220645119252257397073074212243607382664377062922818226714795495927345546747097338838626705452543576221605109569630918783828972861 : Int) * 3976640002174720708155916354481015453279757431769798276070568107916398084862019081854988551753375092809403190370498939420977054655956617742209161016061322990714880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) + ((q11EdgeS000G031082F01LogUp - q11EdgeS000G031082F01LogDown) / q11EdgeS000G031082F01LogDown)) + ((q11EdgeS000G031082F01LogK : Rat) * L2.hi)) = N3.frac (1033308767103926898098220849094276757362571679926220645119252257397073074212243607382664377062922818226714795495927345546747097338838626705452543576221605109569630918783828972861) (379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995805247246 : Int) * 379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 ≤ (1033308767103565048736067446775397470906029988630820837662717995183980756370433764612824256033935345875708694791855866857034761750459338655577137512890397052802452703369376869059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143933737663066979538923797489353303640832613616367226381717880303541321043391950141993452587558118183086494194849584029508438677945187260175477770065433998915241089863499382784 rfl
  have hInt115 : (1033308767103565048736067446775397470906029988630820837662717995183980756370433764612824256033935345875708694791855866857034761750459338655577137512890397052802452703369376869059 : Int) * 1099511627776 < ((2995805247246 : Int)+1) * 379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235308205903705548933587146350770392999158901712020823322887995466684021217161322282226494440923850964538779545012756842395653601103409860320238421804427889084758910136500617215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) + ((q11EdgeS000G031082F01LogK : Rat) * L2.lo))) = N3.frac (2995805247246) 1099511627776 := root129_rdn_cert (2995805247246 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995805247248 : Int)-1) * 379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 < (1033308767103926898098220849094276757362571679926220645119252257397073074212243607382664377062922818226714795495927345546747097338838626705452543576221605109569630918783828972861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162549375287289163313990121530775686813973455538948190109454573342423472508374669572637311325587565475672425235892971123290059801388984821956477094801503991546248216388237787135 rfl
  have hInt119 : (1033308767103926898098220849094276757362571679926220645119252257397073074212243607382664377062922818226714795495927345546747097338838626705452543576221605109569630918783828972861 : Int) * 1099511627776 ≤ (2995805247248 : Int) * 379241943566772528472510943840123696639991515328388049704605875770225342260553272424219947028481969147625273739862340871904092279048597120495716191869861888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216692568279483365158520822309348009826018059789439859595151302427801869752178602851582635702894403671952848503969369748614032477659612298539239097068357896453751783611762212864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) + ((q11EdgeS000G031082F01LogUp - q11EdgeS000G031082F01LogDown) / q11EdgeS000G031082F01LogDown)) + ((q11EdgeS000G031082F01LogK : Rat) * L2.hi))) = N3.frac (2995805247248) 1099511627776 := root129_rup_cert (2995805247248 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082F01LogPositive.lo = N3.frac (1497902623623) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G031082F01LogPositive.hi = N3.frac (187237827953) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995805247246 : Int) * 549755813888 = (1497902623623 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) + ((q11EdgeS000G031082F01LogK : Rat) * L2.lo))) = q11EdgeS000G031082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995805247248 : Int) * 68719476736 = (187237827953 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082F01LogY * q11EdgeS000G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F01LogY) * q11EdgeS000G031082F01LogP6) / ((1 : Rat) - (q11EdgeS000G031082F01LogY ^ 2))))) + ((q11EdgeS000G031082F01LogUp - q11EdgeS000G031082F01LogDown) / q11EdgeS000G031082F01LogDown)) + ((q11EdgeS000G031082F01LogK : Rat) * L2.hi))) = q11EdgeS000G031082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082F01LogValue : QI := ⟨((1497902623623 : Rat) / 549755813888), ((187237827953 : Rat) / 68719476736)⟩
theorem q11EdgeS000G031082F01LogValue_exact : logI q11EdgeS000G031082F01LogArgument = q11EdgeS000G031082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082F01LogArgument q11EdgeS000G031082F01LogK q11EdgeS000G031082F01LogPositive q11EdgeS000G031082F01LogValue q11EdgeS000G031082F01LogK_exact q11EdgeS000G031082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F01LogArgument = N3.frac (381729548106747751947399076570896893424549401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (381729548106747751947399076570896893424549401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381729548106747751947399076570896893424549400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F01LogPositive.lo = N3.frac (1497902623623) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G031082F01LogPositive.hi = N3.frac (187237827953) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G031082F01LogValue.lo = N3.frac (1497902623623) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G031082F01LogValue.hi = N3.frac (187237827953) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497902623623 : Int) * 549755813888 = (1497902623623 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G031082F01LogPositive.lo = q11EdgeS000G031082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187237827953 : Int) * 68719476736 = (187237827953 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G031082F01LogPositive.hi = q11EdgeS000G031082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082F01AtanMagnitude : Rat := ((19535941026877497676549 : Rat) / 276688093550000000000)
def q11EdgeS000G031082F01AtanReduced : Rat := ((276688093550000000000 : Rat) / 19535941026877497676549)
def q11EdgeS000G031082F01AtanRatio : Rat := ((276688093550000000000 : Rat) / 19535941026877497676549)
def q11EdgeS000G031082F01AtanDown : Rat := ((7786207373 : Rat) / 549755813888)
def q11EdgeS000G031082F01AtanUp : Rat := ((15572414747 : Rat) / 1099511627776)
def q11EdgeS000G031082F01AtanIndex : Nat := 0
theorem q11EdgeS000G031082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082F01AtanArgument = q11EdgeS000G031082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082F01AtanArgument = N3.frac (19535941026877497676549) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (19535941026877497676549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535941026877497676549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082F01AtanMagnitude = N3.frac (19535941026877497676549) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19535941026877497676549 : Int) * 276688093550000000000 = (19535941026877497676549 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082F01AtanArgument = q11EdgeS000G031082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082F01AtanMagnitude = q11EdgeS000G031082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G031082F01AtanMagnitude = N3.frac (19535941026877497676549) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (19535941026877497676549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19259252933327497676548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (19535941026877497676549 : Int) = (276688093550000000000 : Int) * 1 * (19535941026877497676549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082F01AtanMagnitude) = N3.frac (276688093550000000000) (19535941026877497676549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082F01AtanReduced = N3.frac (276688093550000000000) (19535941026877497676549) := rfl
  have hInt14 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 19535941026877497676549 = (276688093550000000000 : Int) * 19535941026877497676549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082F01AtanMagnitude) = q11EdgeS000G031082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082F01AtanIndex_exact : atIdx q11EdgeS000G031082F01AtanReduced = q11EdgeS000G031082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G031082F01AtanReduced = N3.frac (276688093550000000000) (19535941026877497676549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19535941026877497676549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19535941026877497676548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 19535941026877497676549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17322436278477497676548 rfl
  have hBridge13 : q11EdgeS000G031082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082F01AtanIndex]
theorem q11EdgeS000G031082F01AtanRatio_exact : (q11EdgeS000G031082F01AtanReduced - (q11EdgeS000G031082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082F01AtanReduced * ((q11EdgeS000G031082F01AtanIndex : Rat) / 4)) = q11EdgeS000G031082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G031082F01AtanReduced = N3.frac (276688093550000000000) (19535941026877497676549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 19535941026877497676549) * (19535941026877497676549 : Int) = (276688093550000000000 : Int) * 19535941026877497676549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082F01AtanReduced - ((q11EdgeS000G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (19535941026877497676549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19535941026877497676549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082F01AtanReduced * ((q11EdgeS000G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082F01AtanReduced * ((q11EdgeS000G031082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (19535941026877497676549 : Int) = (276688093550000000000 : Int) * 19535941026877497676549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F01AtanReduced - ((q11EdgeS000G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F01AtanReduced * ((q11EdgeS000G031082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (19535941026877497676549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082F01AtanRatio = N3.frac (276688093550000000000) (19535941026877497676549) := rfl
  have hInt35 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19535941026877497676549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 19535941026877497676549 = (276688093550000000000 : Int) * 19535941026877497676549 := rfl
  have hBridge38 : ((q11EdgeS000G031082F01AtanReduced - ((q11EdgeS000G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F01AtanReduced * ((q11EdgeS000G031082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082F01AtanDown_exact : rdn q11EdgeS000G031082F01AtanRatio = q11EdgeS000G031082F01AtanDown := by
  have hBridge1 : q11EdgeS000G031082F01AtanRatio = N3.frac (276688093550000000000) (19535941026877497676549) := rfl
  have hInt2 : 0 < (19535941026877497676549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15572414746 : Int) * 19535941026877497676549 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1465139290927614008446 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((15572414746 : Int)+1) * 19535941026877497676549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18070801735949883668102 rfl
  have hBridge5 : (rdn q11EdgeS000G031082F01AtanRatio) = N3.frac (15572414746) 1099511627776 := root129_rdn_cert (15572414746 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15572414746 : Int) * 549755813888 = (7786207373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082F01AtanRatio) = q11EdgeS000G031082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082F01AtanUp_exact : rup q11EdgeS000G031082F01AtanRatio = q11EdgeS000G031082F01AtanUp := by
  have hBridge1 : q11EdgeS000G031082F01AtanRatio = N3.frac (276688093550000000000) (19535941026877497676549) := rfl
  have hInt2 : 0 < (19535941026877497676549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15572414747 : Int)-1) * 19535941026877497676549 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465139290927614008445 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (15572414747 : Int) * 19535941026877497676549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18070801735949883668103 rfl
  have hBridge5 : (rup q11EdgeS000G031082F01AtanRatio) = N3.frac (15572414747) 1099511627776 := root129_rup_cert (15572414747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F01AtanUp = N3.frac (15572414747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15572414747 : Int) * 1099511627776 = (15572414747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082F01AtanRatio) = q11EdgeS000G031082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082F01AtanH0 : Rat := ((1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651 : Rat) / (495 * 2 ^ 390))
def q11EdgeS000G031082F01AtanH1 : Rat := ((1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901 : Rat) / (495 * 2 ^ 312))
def q11EdgeS000G031082F01AtanH2 : Rat := ((2732700018262607961676382540624610574097492396599806826107409610789344891 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G031082F01AtanH3 : Rat := ((9041630757736603732650111424772054128847258872495 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G031082F01AtanH4 : Rat := ((3324000378712931994391823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G031082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F01AtanP1 : Rat := ((60625025255359561129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G031082F01AtanP2 : Rat := ((3675393687212984620077811909995487754641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G031082F01AtanP3 : Rat := ((222820835110676291859837700722071046179361492420419392949689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G031082F01AtanP4 : Rat := ((13508518756005058625169529133931345663956453718344879129980475508978179817038881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G031082F01AtanP5 : Rat := ((818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G031082F01AtanP6 : Rat := ((49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G031082F01AtanH6_exact : hsum (-q11EdgeS000G031082F01AtanDown ^ 2) 6 0 = q11EdgeS000G031082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge8 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (-60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082F01AtanH5_exact : hsum (-q11EdgeS000G031082F01AtanDown ^ 2) 5 1 = q11EdgeS000G031082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge8 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (-60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-60625025255359561129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH6)) = q11EdgeS000G031082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F01AtanDown ^ 2) 5 0 q11EdgeS000G031082F01AtanH6 q11EdgeS000G031082F01AtanH5 q11EdgeS000G031082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_30b691ac33117d77 : q11EdgeS000G031082F01AtanH4 = N3.frac (3324000378712931994391823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanH4_exact : hsum (-q11EdgeS000G031082F01AtanDown ^ 2) 4 2 = q11EdgeS000G031082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge8 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (-60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F01AtanH4 = N3.frac (3324000378712931994391823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30b691ac33117d77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-60625025255359561129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-60625025255359561129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH5) = N3.frac (-60625025255359561129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-60625025255359561129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324000378712931994391823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH5)) = N3.frac (3324000378712931994391823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324000378712931994391823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324000378712931994391823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH5)) = q11EdgeS000G031082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F01AtanDown ^ 2) 4 1 q11EdgeS000G031082F01AtanH5 q11EdgeS000G031082F01AtanH4 q11EdgeS000G031082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_36a8a0d18a6106a4 : q11EdgeS000G031082F01AtanH3 = N3.frac (9041630757736603732650111424772054128847258872495) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanH3_exact : hsum (-q11EdgeS000G031082F01AtanDown ^ 2) 3 3 = q11EdgeS000G031082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge8 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (-60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F01AtanH3 = N3.frac (9041630757736603732650111424772054128847258872495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_36a8a0d18a6106a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F01AtanH4 = N3.frac (3324000378712931994391823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30b691ac33117d77
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-60625025255359561129 : Int) * (3324000378712931994391823 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-201517606908296247884068237135293610546248167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH4) = N3.frac (-201517606908296247884068237135293610546248167) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-201517606908296247884068237135293610546248167 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041630757736603732650111424772054128847258872495 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH4)) = N3.frac (9041630757736603732650111424772054128847258872495) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041630757736603732650111424772054128847258872495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041630757736603732650111424772054128847258872495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH4)) = q11EdgeS000G031082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F01AtanDown ^ 2) 3 2 q11EdgeS000G031082F01AtanH4 q11EdgeS000G031082F01AtanH3 q11EdgeS000G031082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0949c2c8f742162 : q11EdgeS000G031082F01AtanH2 = N3.frac (2732700018262607961676382540624610574097492396599806826107409610789344891) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanH2_exact : hsum (-q11EdgeS000G031082F01AtanDown ^ 2) 2 4 = q11EdgeS000G031082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge8 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (-60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F01AtanH2 = N3.frac (2732700018262607961676382540624610574097492396599806826107409610789344891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c0949c2c8f742162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F01AtanH3 = N3.frac (9041630757736603732650111424772054128847258872495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_36a8a0d18a6106a4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-60625025255359561129 : Int) * (9041630757736603732650111424772054128847258872495 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-78307013291059629556156167418301014629351275933249947389996367035265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH3) = N3.frac (-78307013291059629556156167418301014629351275933249947389996367035265) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-78307013291059629556156167418301014629351275933249947389996367035265 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732700018262607961676382540624610574097492396599806826107409610789344891 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH3)) = N3.frac (2732700018262607961676382540624610574097492396599806826107409610789344891) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732700018262607961676382540624610574097492396599806826107409610789344891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732700018262607961676382540624610574097492396599806826107409610789344891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH3)) = q11EdgeS000G031082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F01AtanDown ^ 2) 2 3 q11EdgeS000G031082F01AtanH3 q11EdgeS000G031082F01AtanH2 q11EdgeS000G031082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96d3742d5d5030a6 : q11EdgeS000G031082F01AtanH1 = N3.frac (1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanH1_exact : hsum (-q11EdgeS000G031082F01AtanDown ^ 2) 1 5 = q11EdgeS000G031082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge8 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (-60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F01AtanH1 = N3.frac (1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96d3742d5d5030a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F01AtanH2 = N3.frac (2732700018262607961676382540624610574097492396599806826107409610789344891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c0949c2c8f742162
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-60625025255359561129 : Int) * (2732700018262607961676382540624610574097492396599806826107409610789344891 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-165670007622492141602579587599592828368143398719241597483073443300310841376701089635178341939 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH2) = N3.frac (-165670007622492141602579587599592828368143398719241597483073443300310841376701089635178341939) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-165670007622492141602579587599592828368143398719241597483073443300310841376701089635178341939 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH2)) = N3.frac (1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH2)) = q11EdgeS000G031082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F01AtanDown ^ 2) 1 4 q11EdgeS000G031082F01AtanH2 q11EdgeS000G031082F01AtanH1 q11EdgeS000G031082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12ee74a2e4647278 : q11EdgeS000G031082F01AtanH0 = N3.frac (1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanH0_exact : hsum (-q11EdgeS000G031082F01AtanDown ^ 2) 0 6 = q11EdgeS000G031082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge8 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (-60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F01AtanH0 = N3.frac (1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_12ee74a2e4647278
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F01AtanH1 = N3.frac (1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96d3742d5d5030a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-60625025255359561129 : Int) * (1376544724238276584402063754466994543536656255776467114032446087848364746790676778417352104253901 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-83453058672077480542216362582383533099343113876012938199105908252385939442614851099253865119741967013065813346214229 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH1) = N3.frac (-83453058672077480542216362582383533099343113876012938199105908252385939442614851099253865119741967013065813346214229) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-83453058672077480542216362582383533099343113876012938199105908252385939442614851099253865119741967013065813346214229 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH1)) = N3.frac (1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F01AtanDown ^ 2)) * q11EdgeS000G031082F01AtanH1)) = q11EdgeS000G031082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F01AtanDown ^ 2) 0 5 q11EdgeS000G031082F01AtanH1 q11EdgeS000G031082F01AtanH0 q11EdgeS000G031082F01AtanH1_exact hBridge33
theorem q11EdgeS000G031082F01AtanP0_exact : (q11EdgeS000G031082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ae54bd800f6b8558 : q11EdgeS000G031082F01AtanP1 = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanP1_exact : (q11EdgeS000G031082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G031082F01AtanP1 = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ae54bd800f6b8558
  have hBridge2 : q11EdgeS000G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge10 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (60625025255359561129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F01AtanP0 * (q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60625025255359561129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (60625025255359561129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F01AtanP0 * (q11EdgeS000G031082F01AtanDown ^ 2)) = q11EdgeS000G031082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01AtanDown ^ 2) 0 q11EdgeS000G031082F01AtanP0 q11EdgeS000G031082F01AtanP1 q11EdgeS000G031082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7f1f631bdb9b79b : q11EdgeS000G031082F01AtanP2 = N3.frac (3675393687212984620077811909995487754641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanP2_exact : (q11EdgeS000G031082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G031082F01AtanP2 = N3.frac (3675393687212984620077811909995487754641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a7f1f631bdb9b79b
  have hBridge2 : q11EdgeS000G031082F01AtanP1 = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ae54bd800f6b8558
  have hBridge3 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge10 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60625025255359561129 : Int) * (60625025255359561129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3675393687212984620077811909995487754641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F01AtanP1 * (q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (3675393687212984620077811909995487754641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3675393687212984620077811909995487754641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3675393687212984620077811909995487754641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F01AtanP1 * (q11EdgeS000G031082F01AtanDown ^ 2)) = q11EdgeS000G031082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01AtanDown ^ 2) 1 q11EdgeS000G031082F01AtanP1 q11EdgeS000G031082F01AtanP2 q11EdgeS000G031082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e50a89fdcbe9f06 : q11EdgeS000G031082F01AtanP3 = N3.frac (222820835110676291859837700722071046179361492420419392949689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanP3_exact : (q11EdgeS000G031082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G031082F01AtanP3 = N3.frac (222820835110676291859837700722071046179361492420419392949689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9e50a89fdcbe9f06
  have hBridge2 : q11EdgeS000G031082F01AtanP2 = N3.frac (3675393687212984620077811909995487754641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a7f1f631bdb9b79b
  have hBridge3 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge10 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3675393687212984620077811909995487754641 : Int) * (60625025255359561129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (222820835110676291859837700722071046179361492420419392949689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F01AtanP2 * (q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (222820835110676291859837700722071046179361492420419392949689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222820835110676291859837700722071046179361492420419392949689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (222820835110676291859837700722071046179361492420419392949689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F01AtanP2 * (q11EdgeS000G031082F01AtanDown ^ 2)) = q11EdgeS000G031082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01AtanDown ^ 2) 2 q11EdgeS000G031082F01AtanP2 q11EdgeS000G031082F01AtanP3 q11EdgeS000G031082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8f0ab6a993ccb5ff : q11EdgeS000G031082F01AtanP4 = N3.frac (13508518756005058625169529133931345663956453718344879129980475508978179817038881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanP4_exact : (q11EdgeS000G031082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G031082F01AtanP4 = N3.frac (13508518756005058625169529133931345663956453718344879129980475508978179817038881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f0ab6a993ccb5ff
  have hBridge2 : q11EdgeS000G031082F01AtanP3 = N3.frac (222820835110676291859837700722071046179361492420419392949689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9e50a89fdcbe9f06
  have hBridge3 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge10 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222820835110676291859837700722071046179361492420419392949689 : Int) * (60625025255359561129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13508518756005058625169529133931345663956453718344879129980475508978179817038881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F01AtanP3 * (q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (13508518756005058625169529133931345663956453718344879129980475508978179817038881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13508518756005058625169529133931345663956453718344879129980475508978179817038881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13508518756005058625169529133931345663956453718344879129980475508978179817038881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F01AtanP3 * (q11EdgeS000G031082F01AtanDown ^ 2)) = q11EdgeS000G031082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01AtanDown ^ 2) 3 q11EdgeS000G031082F01AtanP3 q11EdgeS000G031082F01AtanP4 q11EdgeS000G031082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_188b454abc37817d : q11EdgeS000G031082F01AtanP5 = N3.frac (818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanP5_exact : (q11EdgeS000G031082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G031082F01AtanP5 = N3.frac (818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_188b454abc37817d
  have hBridge2 : q11EdgeS000G031082F01AtanP4 = N3.frac (13508518756005058625169529133931345663956453718344879129980475508978179817038881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f0ab6a993ccb5ff
  have hBridge3 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge10 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13508518756005058625169529133931345663956453718344879129980475508978179817038881 : Int) * (60625025255359561129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F01AtanP4 * (q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F01AtanP4 * (q11EdgeS000G031082F01AtanDown ^ 2)) = q11EdgeS000G031082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01AtanDown ^ 2) 4 q11EdgeS000G031082F01AtanP4 q11EdgeS000G031082F01AtanP5 q11EdgeS000G031082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_833ad69cffba1f39 : q11EdgeS000G031082F01AtanP6 = N3.frac (49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanP6_exact : (q11EdgeS000G031082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G031082F01AtanP6 = N3.frac (49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_833ad69cffba1f39
  have hBridge2 : q11EdgeS000G031082F01AtanP5 = N3.frac (818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_188b454abc37817d
  have hBridge3 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7786207373 : Int) * (7786207373 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60625025255359561129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F01AtanDown ^ 2) = (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanDown) := pow_two q11EdgeS000G031082F01AtanDown
  have hBridge10 : (q11EdgeS000G031082F01AtanDown ^ 2) = N3.frac (60625025255359561129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (818954290745305000313685136810023252025289496750318391160793088140055448173878483913319168489256649 : Int) * (60625025255359561129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F01AtanP5 * (q11EdgeS000G031082F01AtanDown ^ 2)) = N3.frac (49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F01AtanP5 * (q11EdgeS000G031082F01AtanDown ^ 2)) = q11EdgeS000G031082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F01AtanDown ^ 2) 5 q11EdgeS000G031082F01AtanP5 q11EdgeS000G031082F01AtanP6 q11EdgeS000G031082F01AtanP5_exact hBridge19
def q11EdgeS000G031082F01AtanSeries : QI := ⟨((38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Rat) / (6435 * 2 ^ 507)), ((38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G031082F01AtanShifted : QI := ⟨((38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Rat) / (6435 * 2 ^ 507)), ((38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G031082F01AtanPositive : QI := ⟨((80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353 : Rat) / (122737884521484375 * 2 ^ 507)), ((80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS000G031082F01AtanValue : QI := ⟨((1711537452537 : Rat) / 1099511627776), ((1711537452539 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_255cac74b74470a8 : q11EdgeS000G031082F01AtanSeries.lo = N3.frac (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f003f50aab3cce8d : q11EdgeS000G031082F01AtanSeries.hi = N3.frac (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanSeries_exact : atser q11EdgeS000G031082F01AtanRatio = q11EdgeS000G031082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082F01AtanRatio q11EdgeS000G031082F01AtanDown q11EdgeS000G031082F01AtanUp q11EdgeS000G031082F01AtanH0 q11EdgeS000G031082F01AtanP6 q11EdgeS000G031082F01AtanSeries
    q11EdgeS000G031082F01AtanDown_exact q11EdgeS000G031082F01AtanUp_exact q11EdgeS000G031082F01AtanH0_exact q11EdgeS000G031082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F01AtanDown = N3.frac (7786207373) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G031082F01AtanUp = N3.frac (15572414747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082F01AtanH0 = N3.frac (1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_12ee74a2e4647278
  have hBridge7 : q11EdgeS000G031082F01AtanP6 = N3.frac (49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_833ad69cffba1f39
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7786207373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7786207373 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (7786207373 : Int) * (1248172103243105023964457774009967301811826796974469337502402829138252079781589017318504701089634385533740908919573716651 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (9718526833044381549005402809943575180856162065201587248423634313452317579927992636301165992959272386517138005301306336605029067823 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanH0) = N3.frac (9718526833044381549005402809943575180856162065201587248423634313452317579927992636301165992959272386517138005301306336605029067823) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7786207373 : Int) * (49649124559419192546074720458587923773112337058188757521417436046155540905948761565614086556521465920161008840085196721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (386578379707545093599953630643571233250969257959730433838969645953332240906701346862403424019047619180325876377789536657205623933 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanP6) = N3.frac (386578379707545093599953630643571233250969257959730433838969645953332240906701346862403424019047619180325876377789536657205623933) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (386578379707545093599953630643571233250969257959730433838969645953332240906701346862403424019047619180325876377789536657205623933 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (386578379707545093599953630643571233250969257959730433838969645953332240906701346862403424019047619180325876377789536657205623933 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanP6) / (13 : Rat)) = N3.frac (386578379707545093599953630643571233250969257959730433838969645953332240906701346862403424019047619180325876377789536657205623933) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((9718526833044381549005402809943575180856162065201587248423634313452317579927992636301165992959272386517138005301306336605029067823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (386578379707545093599953630643571233250969257959730433838969645953332240906701346862403424019047619180325876377789536657205623933 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanH0) - ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanP6) / (13 : Rat))) = N3.frac (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((9718526833044381549005402809943575180856162065201587248423634313452317579927992636301165992959272386517138005301306336605029067823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (386578379707545093599953630643571233250969257959730433838969645953332240906701346862403424019047619180325876377789536657205623933 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (38184178555526072401259845605853190049992159014003011789111196740425817266711732420578710609478336920209916352760985088065695652818722599662304111187015091 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanH0) + ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanP6) / (13 : Rat))) = N3.frac (38184178555526072401259845605853190049992159014003011789111196740425817266711732420578710609478336920209916352760985088065695652818722599662304111187015091) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15572414747 : Int) * 549755813888 - (7786207373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G031082F01AtanUp - q11EdgeS000G031082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((38184178555526072401259845605853190049992159014003011789111196740425817266711732420578710609478336920209916352760985088065695652818722599662304111187015091 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanH0) + ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F01AtanUp - q11EdgeS000G031082F01AtanDown)) = N3.frac (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082F01AtanSeries.lo = N3.frac (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_255cac74b74470a8
  have hBridge52 : q11EdgeS000G031082F01AtanSeries.hi = N3.frac (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f003f50aab3cce8d
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanH0) - ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanP6) / (13 : Rat))) = q11EdgeS000G031082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanH0) + ((q11EdgeS000G031082F01AtanDown * q11EdgeS000G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F01AtanUp - q11EdgeS000G031082F01AtanDown)) = q11EdgeS000G031082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1a7348c7e68e9462 : q11EdgeS000G031082F01AtanShifted.lo = N3.frac (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0446c6c363c12b86 : q11EdgeS000G031082F01AtanShifted.hi = N3.frac (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanShifted_exact : atanS q11EdgeS000G031082F01AtanReduced = q11EdgeS000G031082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082F01AtanReduced q11EdgeS000G031082F01AtanRatio q11EdgeS000G031082F01AtanIndex q11EdgeS000G031082F01AtanSeries q11EdgeS000G031082F01AtanShifted
    q11EdgeS000G031082F01AtanIndex_exact q11EdgeS000G031082F01AtanRatio_exact q11EdgeS000G031082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F01AtanSeries.lo = N3.frac (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_255cac74b74470a8
  have hBridge5 : q11EdgeS000G031082F01AtanSeries.hi = N3.frac (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f003f50aab3cce8d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082F01AtanSeries.lo) = N3.frac (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082F01AtanSeries.hi) = N3.frac (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082F01AtanShifted.lo = N3.frac (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a7348c7e68e9462
  have hBridge17 : q11EdgeS000G031082F01AtanShifted.hi = N3.frac (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0446c6c363c12b86
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082F01AtanSeries.lo) = q11EdgeS000G031082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082F01AtanSeries.hi) = q11EdgeS000G031082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_34c67c146db0c358 : q11EdgeS000G031082F01AtanPositive.lo = N3.frac (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b82a6966464eea3c : q11EdgeS000G031082F01AtanPositive.hi = N3.frac (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F01AtanPositive_exact : atanP q11EdgeS000G031082F01AtanMagnitude = q11EdgeS000G031082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082F01AtanMagnitude q11EdgeS000G031082F01AtanReduced q11EdgeS000G031082F01AtanShifted q11EdgeS000G031082F01AtanPositive
    q11EdgeS000G031082F01AtanReduced_exact q11EdgeS000G031082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F01AtanMagnitude = N3.frac (19535941026877497676549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (19535941026877497676549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19259252933327497676548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082F01AtanShifted.lo = N3.frac (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a7348c7e68e9462
  have hBridge24 : q11EdgeS000G031082F01AtanShifted.hi = N3.frac (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0446c6c363c12b86
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (38184178557978276004932136866710194221588719704614856155328126593426143809093234756919676401162195535104151073758725115136771289822165925284401293309326771 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F01AtanShifted.hi) = N3.frac (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (38184178555526072401259462893257279580349495059908674653590278280860437133582231840629216810559839285876522573371206230922707130201108588021013477619321421 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F01AtanShifted.lo) = N3.frac (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082F01AtanPositive.lo = N3.frac (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34c67c146db0c358
  have hBridge46 : q11EdgeS000G031082F01AtanPositive.hi = N3.frac (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b82a6966464eea3c
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F01AtanShifted.hi) = q11EdgeS000G031082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F01AtanShifted.lo) = q11EdgeS000G031082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082F01AtanValue_exact : atanI q11EdgeS000G031082F01AtanArgument = q11EdgeS000G031082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082F01AtanArgument q11EdgeS000G031082F01AtanMagnitude q11EdgeS000G031082F01AtanPositive q11EdgeS000G031082F01AtanValue
    q11EdgeS000G031082F01AtanMagnitude_exact q11EdgeS000G031082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F01AtanArgument = N3.frac (19535941026877497676549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (19535941026877497676549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535941026877497676549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F01AtanPositive.lo = N3.frac (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34c67c146db0c358
  have hBridge10 : q11EdgeS000G031082F01AtanPositive.hi = N3.frac (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b82a6966464eea3c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1711537452537 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12931035826471545145234935887538488755875529977214102066561273169379041920330384076182503195467108098903391408632384326444448604501807381810372521224935106028751896444928 rfl
  have hInt13 : (80052152804030249836324623341153658908622068579266580856892897720301401821389240461187574872283173809479896762741472748454328255679816983479369079261403332047219132715353 : Int) * 1099511627776 < ((1711537452537 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38495401092013984477652944237182215698504576385791566684232134920705481956290906843431371423959633237195133523889219816486003167648516115011329322128664893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS000G031082F01AtanPositive.lo) = N3.frac (1711537452537) 1099511627776 := root129_rdn_cert (1711537452537 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1711537452539 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12931036109199398044913354721673611231812101361558177360807723919408609025850202735126821554458058652253070898968682276636940859318198683268261934280383887170034410192895 rfl
  have hInt17 : (80052152804077021908490185128816401243344616970458463292695869882834007273059295661509870576509007090731019963131764392837268087976798808997171282726837973937760747400871 : Int) * 1099511627776 ≤ (1711537452539 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38495400809286131577974525403047093222568005001447491389985684170675914850771088184487053064968682683845454033552921866293510912832124813553439909073216112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS000G031082F01AtanPositive.hi) = N3.frac (1711537452539) 1099511627776 := root129_rup_cert (1711537452539 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082F01AtanValue.lo = N3.frac (1711537452537) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082F01AtanValue.hi = N3.frac (1711537452539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711537452537 : Int) * 1099511627776 = (1711537452537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082F01AtanPositive.lo) = q11EdgeS000G031082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711537452539 : Int) * 1099511627776 = (1711537452539 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082F01AtanPositive.hi) = q11EdgeS000G031082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082F01 : EV := ⟨⟨((1650337305223 : Rat) / 1099511627776), ((412584326307 : Rat) / 274877906944)⟩, ⟨((1497902623623 : Rat) / 1099511627776), ((187237827953 : Rat) / 137438953472)⟩, ⟨((1711537452537 : Rat) / 1099511627776), ((1711537452539 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082F01AtU_exact : edge q11EdgeS000G031082F01U q11EdgeS000G031082Y = q11EdgeS000G031082F01 := by
  refine q11Edge082_exact q11EdgeS000G031082F01U q11EdgeS000G031082Y q11EdgeS000G031082F01LogArgument q11EdgeS000G031082F01AtanArgument q11EdgeS000G031082F01LogValue q11EdgeS000G031082F01AtanValue q11EdgeS000G031082F01
    q11EdgeS000G031082F01LogArgument_exact q11EdgeS000G031082F01AtanArgument_exact q11EdgeS000G031082F01LogValue_exact q11EdgeS000G031082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F01U = N3.frac (19535941026877497676549) (5002919711718401005000) := rfl
  have hBridge5 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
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
  have hInt17 : 0 < (5002919711718401005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002919711718401004999 rfl
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (19535941026877497676549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535941026877497676549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082F01LogValue.lo = N3.frac (1497902623623) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G031082F01LogValue.hi = N3.frac (187237827953) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497902623623 : Int) * (1099511627776 : Int) = (1497902623623 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.lo) = N3.frac (1497902623623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (187237827953 : Int) * (137438953472 : Int) = (187237827953 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.hi) = N3.frac (187237827953) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082F01AtanValue.lo = N3.frac (1711537452537) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082F01AtanValue.hi = N3.frac (1711537452539) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497902623623 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398390995847 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.lo) - (1 : Rat)) = N3.frac (398390995847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (423136030451087365472266485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19535941026877497676549 : Int) * (398390995847 : Int) * (423136030451087365472266485760000 : Int) = (598687923115845391710444985253231 : Int) * 5002919711718401005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.lo) - (1 : Rat))) = N3.frac (598687923115845391710444985253231) (423136030451087365472266485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1711537452537 : Int) * (8594950618537712111155412992 : Int) = (739940679346697095056796875 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082F01AtanValue.lo) = N3.frac (739940679346697095056796875) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (423136030451087365472266485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((598687923115845391710444985253231 : Int) * 8594950618537712111155412992 + (739940679346697095056796875 : Int) * 423136030451087365472266485760000) * (5500768395864135751139464314880000 : Int) = (8256505035287876233072134808292003 : Int) * 423136030451087365472266485760000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F01AtanValue.lo)) = N3.frac (8256505035287876233072134808292003) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((187237827953 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49798874481 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.hi) - (1 : Rat)) = N3.frac (49798874481) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687596049483016968892433039360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19535941026877497676549 : Int) * (49798874481 : Int) * (687596049483016968892433039360000 : Int) = (972867875065690754157832788246069 : Int) * 5002919711718401005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.hi) - (1 : Rat))) = N3.frac (972867875065690754157832788246069) (687596049483016968892433039360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1711537452539 : Int) * (8594950618537712111155412992 : Int) = (739940679347561745349140625 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082F01AtanValue.hi) = N3.frac (739940679347561745349140625) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687596049483016968892433039360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687596049483016968892433039360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((972867875065690754157832788246069 : Int) * 8594950618537712111155412992 + (739940679347561745349140625 : Int) * 687596049483016968892433039360000) * (687596049483016968892433039360000 : Int) = (1032063129413495693785764038246069 : Int) * 687596049483016968892433039360000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F01AtanValue.hi)) = N3.frac (1032063129413495693785764038246069) (687596049483016968892433039360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500768395864135751139464314880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1650337305223 : Int) * 5500768395864135751139464314880000 ≤ (8256505035287876233072134808292003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3850823815809619225618780235235328 rfl
  have hInt80 : (8256505035287876233072134808292003 : Int) * 1099511627776 < ((1650337305223 : Int)+1) * 5500768395864135751139464314880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1649944580054516525520684079644671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F01AtanValue.lo))) = N3.frac (1650337305223) 1099511627776 := root129_rdn_cert (1650337305223 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687596049483016968892433039360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1650337305228 : Int)-1) * 687596049483016968892433039360000 < (1032063129413495693785764038246069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492023512900236498854821488492543 rfl
  have hInt84 : (1032063129413495693785764038246069 : Int) * 1099511627776 ≤ (1650337305228 : Int) * 687596049483016968892433039360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195572536582780470037611550867456 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F01AtanValue.hi))) = N3.frac (1650337305228) 1099511627776 := root129_rup_cert (1650337305228 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082F01.g.lo = N3.frac (1650337305223) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1650337305223 : Int) * 1099511627776 = (1650337305223 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F01AtanValue.lo))) = q11EdgeS000G031082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082F01.g.hi = N3.frac (412584326307) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1650337305228 : Int) * 274877906944 = (412584326307 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F01AtanValue.hi))) = q11EdgeS000G031082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082F01.l.lo = N3.frac (1497902623623) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497902623623 : Int) * 1099511627776 = (1497902623623 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.lo) = q11EdgeS000G031082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082F01.l.hi = N3.frac (187237827953) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (187237827953 : Int) * 137438953472 = (187237827953 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F01LogValue.hi) = q11EdgeS000G031082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082F01.a.lo = N3.frac (1711537452537) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711537452537 : Int) * 1099511627776 = (1711537452537 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082F01AtanValue.lo = q11EdgeS000G031082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082F01.a.hi = N3.frac (1711537452539) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711537452539 : Int) * 1099511627776 = (1711537452539 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082F01AtanValue.hi = q11EdgeS000G031082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082F01_exact : edge (q11EdgeS000G031082X + frequencyEdge 1) q11EdgeS000G031082Y = q11EdgeS000G031082F01 := by
  rw [q11EdgeS000G031082F01U_exact]
  exact q11EdgeS000G031082F01AtU_exact

end Li2Lean.P0.Q11Data
end
