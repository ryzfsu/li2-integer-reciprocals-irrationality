/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G026.Coordinates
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
def q11EdgeS000G026082F03U : Rat := ((1181556847177883215869 : Rat) / 200082645882704405000)
def q11EdgeS000G026082F03LogArgument : Rat := ((1396163263767637706436534448573897253425161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082F03AtanArgument : Rat := ((393852282392627738623 : Rat) / 3103414870000000000)
theorem q11EdgeS000G026082F03U_exact : q11EdgeS000G026082X + frequencyEdge 3 = q11EdgeS000G026082F03U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 2 + (7 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (1181556847177883215869 : Int) * 200082645882704405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G026082X + frequencyEdge 3) = N3.frac (1181556847177883215869) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082F03U = N3.frac (1181556847177883215869) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1181556847177883215869 : Int) * 200082645882704405000 = (1181556847177883215869 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X + frequencyEdge 3) = q11EdgeS000G026082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082F03LogArgument_exact : q11EdgeS000G026082F03U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082F03LogArgument := by
  have hBridge1 : q11EdgeS000G026082F03U = N3.frac (1181556847177883215869) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1181556847177883215869 : Int) * (1181556847177883215869 : Int) * (40033065183423689990269516606404025000000 : Int) = (1396076583112939672384434448573897253425161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082F03U * q11EdgeS000G026082F03U) = N3.frac (1396076583112939672384434448573897253425161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03U ^ 2) = (q11EdgeS000G026082F03U * q11EdgeS000G026082F03U) := pow_two q11EdgeS000G026082F03U
  have hBridge8 : (q11EdgeS000G026082F03U ^ 2) = N3.frac (1396076583112939672384434448573897253425161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt10 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1862048922000000 : Int) * (1862048922000000 : Int) * (1601322607336947599610780664256161 : Int) = (3467226187921362084000000000000 : Int) * 40016529176540881 * 40016529176540881 := rfl
  have hBridge14 : (q11EdgeS000G026082Y * q11EdgeS000G026082Y) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G026082Y ^ 2) = (q11EdgeS000G026082Y * q11EdgeS000G026082Y) := pow_two q11EdgeS000G026082Y
  have hBridge16 : (q11EdgeS000G026082Y ^ 2) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := hBridge15.trans hBridge14
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1396076583112939672384434448573897253425161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (1396163263767637706436534448573897253425161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082F03U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (1396163263767637706436534448573897253425161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082F03LogArgument = N3.frac (1396163263767637706436534448573897253425161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1396163263767637706436534448573897253425161 : Int) * 40033065183423689990269516606404025000000 = (1396163263767637706436534448573897253425161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082F03U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082F03AtanArgument_exact : q11EdgeS000G026082F03U / q11EdgeS000G026082Y = q11EdgeS000G026082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G026082F03U = N3.frac (1181556847177883215869) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1181556847177883215869 : Int) * 40016529176540881 * (3103414870000000000 : Int) = (393852282392627738623 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082F03U / q11EdgeS000G026082Y) = N3.frac (393852282392627738623) (3103414870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082F03AtanArgument = N3.frac (393852282392627738623) (3103414870000000000) := rfl
  have hInt10 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393852282392627738623 : Int) * 3103414870000000000 = (393852282392627738623 : Int) * 3103414870000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082F03U / q11EdgeS000G026082Y) = q11EdgeS000G026082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082F03LogK : Int := 5
def q11EdgeS000G026082F03LogDown : Rat := ((1198304557551 : Rat) / 1099511627776)
def q11EdgeS000G026082F03LogUp : Rat := ((74894034847 : Rat) / 68719476736)
def q11EdgeS000G026082F03LogY : Rat := ((98792929775 : Rat) / 2297816185327)
theorem q11EdgeS000G026082F03LogK_exact : logRed q11EdgeS000G026082F03LogArgument = q11EdgeS000G026082F03LogK := by
  have hBridge1 : q11EdgeS000G026082F03LogArgument = N3.frac (1396163263767637706436534448573897253425161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4233209683749831511566073675065097735559 : Int) * 1396163263767637706436534448573897253425161 + (147634257361941034419588463951588861549351 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082F03LogArgument.num = (1396163263767637706436534448573897253425161 : Int) ∧ q11EdgeS000G026082F03LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (-4233209683749831511566073675065097735559) (147634257361941034419588463951588861549351) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1396163263767637706436534448573897253425161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1396163263767637706436534448573897253425161 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1396163263767637706436534448573897253425161 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2562116171739116159377249062809857600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1396163263767637706436534448573897253425161 : Int) * 1 * (2562116171739116159377249062809857600000000 : Int) = (1396163263767637706436534448573897253425161 : Int) * 40033065183423689990269516606404025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082F03LogArgument / pow2z (6 : Int)) = N3.frac (1396163263767637706436534448573897253425161) (2562116171739116159377249062809857600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2562116171739116159377249062809857600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562116171739116159377249062809857599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1396163263767637706436534448573897253425161 : Int) * 3 ≤ (4 : Int) * 2562116171739116159377249062809857600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6059974895653551518199392905517738639724517 rfl
  have hBridge42 : (q11EdgeS000G026082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2562116171739116159377249062809857600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562116171739116159377249062809857599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1396163263767637706436534448573897253425161 : Int) * 3 < (2 : Int) * 2562116171739116159377249062809857600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935742552175319199444894779898023439724516 rfl
  have hBridge46 : (q11EdgeS000G026082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G026082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1396163263767637706436534448573897253425161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G026082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS000G026082F03LogDown_exact : rdn (q11EdgeS000G026082F03LogArgument / pow2z q11EdgeS000G026082F03LogK) = q11EdgeS000G026082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogArgument = N3.frac (1396163263767637706436534448573897253425161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1281058085869558079688624531404928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1396163263767637706436534448573897253425161 : Int) * 1 * (1281058085869558079688624531404928800000000 : Int) = (1396163263767637706436534448573897253425161 : Int) * 40033065183423689990269516606404025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F03LogArgument / pow2z q11EdgeS000G026082F03LogK) = N3.frac (1396163263767637706436534448573897253425161) (1281058085869558079688624531404928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281058085869558079688624531404928800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198304557551 : Int) * 1281058085869558079688624531404928800000000 ≤ (1396163263767637706436534448573897253425161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1156417453094805034836420833016993704871936 rfl
  have hInt18 : (1396163263767637706436534448573897253425161 : Int) * 1099511627776 < ((1198304557551 : Int)+1) * 1281058085869558079688624531404928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124640632774753044852203698387935095128063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082F03LogArgument / pow2z q11EdgeS000G026082F03LogK)) = N3.frac (1198304557551) 1099511627776 := root129_rdn_cert (1198304557551 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F03LogDown = N3.frac (1198304557551) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198304557551 : Int) * 1099511627776 = (1198304557551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082F03LogArgument / pow2z q11EdgeS000G026082F03LogK)) = q11EdgeS000G026082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F03LogUp_exact : rup (q11EdgeS000G026082F03LogArgument / pow2z q11EdgeS000G026082F03LogK) = q11EdgeS000G026082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogArgument = N3.frac (1396163263767637706436534448573897253425161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1281058085869558079688624531404928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1396163263767637706436534448573897253425161 : Int) * 1 * (1281058085869558079688624531404928800000000 : Int) = (1396163263767637706436534448573897253425161 : Int) * 40033065183423689990269516606404025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F03LogArgument / pow2z q11EdgeS000G026082F03LogK) = N3.frac (1396163263767637706436534448573897253425161) (1281058085869558079688624531404928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281058085869558079688624531404928800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198304557552 : Int)-1) * 1281058085869558079688624531404928800000000 < (1396163263767637706436534448573897253425161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156417453094805034836420833016993704871935 rfl
  have hInt18 : (1396163263767637706436534448573897253425161 : Int) * 1099511627776 ≤ (1198304557552 : Int) * 1281058085869558079688624531404928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124640632774753044852203698387935095128064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082F03LogArgument / pow2z q11EdgeS000G026082F03LogK)) = N3.frac (1198304557552) 1099511627776 := root129_rup_cert (1198304557552 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F03LogUp = N3.frac (74894034847) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198304557552 : Int) * 68719476736 = (74894034847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082F03LogArgument / pow2z q11EdgeS000G026082F03LogK)) = q11EdgeS000G026082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F03LogY_exact : logCoordinate q11EdgeS000G026082F03LogDown = q11EdgeS000G026082F03LogY := by
  have hBridge1 : q11EdgeS000G026082F03LogDown = N3.frac (1198304557551) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198304557551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98792929775 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082F03LogDown - (1 : Rat)) = N3.frac (98792929775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198304557551 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297816185327 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082F03LogDown + (1 : Rat)) = N3.frac (2297816185327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98792929775 : Int) * 1099511627776 * (2297816185327 : Int) = (98792929775 : Int) * 1099511627776 * (2297816185327 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082F03LogDown - (1 : Rat)) / (q11EdgeS000G026082F03LogDown + (1 : Rat))) = N3.frac (98792929775) (2297816185327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082F03LogDown = ((q11EdgeS000G026082F03LogDown - (1 : Rat)) / (q11EdgeS000G026082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082F03LogDown = N3.frac (98792929775) (2297816185327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt23 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98792929775 : Int) * 2297816185327 = (98792929775 : Int) * 2297816185327 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082F03LogDown = q11EdgeS000G026082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082F03LogH0 : Rat := ((2845469205773227855075884956993546550941205219664824030006593604766337049258872254482541039963238193820909602285661678200059132 : Rat) / 2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757)
def q11EdgeS000G026082F03LogH1 : Rat := ((179728231361862473618309098386469006671925162396506223897046064394722627811435765836653386290508554311 : Rat) / 538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933)
def q11EdgeS000G026082F03LogH2 : Rat := ((102140695839632133713415602658073204475442881798889498011871990425674828147552 : Rat) / 510029086341087142431329937378964179880406240711712971486360100777043220753385)
def q11EdgeS000G026082F03LogH3 : Rat := ((2763892982449625996947901148206772420800332165840559 : Rat) / 19319432781198314174127751959753297214799190835111413)
def q11EdgeS000G026082F03LogH4 : Rat := ((58167391823819738845021844 : Rat) / 522715962933521874999595971)
def q11EdgeS000G026082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F03LogP1 : Rat := ((9760042973528081550625 : Rat) / 5279959221550726010096929)
def q11EdgeS000G026082F03LogP2 : Rat := ((95258438845114875983975820140360504437890625 : Rat) / 27877969381238548591814937892861900742855975231041)
def q11EdgeS000G026082F03LogP3 : Rat := ((929726456719517904820614661878709938777997389803896600254150390625 : Rat) / 147194541512579261884943704871273933587418828488228851799815324899579573089)
def q11EdgeS000G026082F03LogP4 : Rat := ((9074170171208490747813652922090195269385972851512346540568954815434113835498199462890625 : Rat) / 777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681)
def q11EdgeS000G026082F03LogP5 : Rat := ((88564290820101538895781059839978726474811358988138234411071679705808242813306287138710674140586948394775390625 : Rat) / 4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649)
def q11EdgeS000G026082F03LogP6 : Rat := ((864391284324229599872536786017709686150773546036590087575226510721628913842554339368650687921200287039341426138811171054840087890625 : Rat) / 21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921)
theorem q11EdgeS000G026082F03LogH6_exact : hsum (q11EdgeS000G026082F03LogY ^ 2) 6 0 = q11EdgeS000G026082F03LogH6 := by
  have hBridge1 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt2 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge6 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge8 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082F03LogH5_exact : hsum (q11EdgeS000G026082F03LogY ^ 2) 5 1 = q11EdgeS000G026082F03LogH5 := by
  have hBridge1 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt2 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge6 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge8 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9760042973528081550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5279959221550726010096929 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH6)) = q11EdgeS000G026082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 5 0 q11EdgeS000G026082F03LogH6 q11EdgeS000G026082F03LogH5 q11EdgeS000G026082F03LogH6_exact hBridge32
theorem q11EdgeS000G026082F03LogH4_exact : hsum (q11EdgeS000G026082F03LogY ^ 2) 4 2 = q11EdgeS000G026082F03LogH4 := by
  have hBridge1 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt2 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge6 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge8 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogH4 = N3.frac (58167391823819738845021844) (522715962933521874999595971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58079551437057986111066219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9760042973528081550625 : Int) * (1 : Int) * (58079551437057986111066219 : Int) = (9760042973528081550625 : Int) * 5279959221550726010096929 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH5) = N3.frac (9760042973528081550625) (58079551437057986111066219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58079551437057986111066219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522715962933521874999595971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58079551437057986111066219 + (9760042973528081550625 : Int) * 9) * (522715962933521874999595971 : Int) = (58167391823819738845021844 : Int) * 9 * 58079551437057986111066219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH5)) = N3.frac (58167391823819738845021844) (522715962933521874999595971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522715962933521874999595971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522715962933521874999595971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58167391823819738845021844 : Int) * 522715962933521874999595971 = (58167391823819738845021844 : Int) * 522715962933521874999595971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH5)) = q11EdgeS000G026082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 4 1 q11EdgeS000G026082F03LogH5 q11EdgeS000G026082F03LogH4 q11EdgeS000G026082F03LogH5_exact hBridge32
theorem q11EdgeS000G026082F03LogH3_exact : hsum (q11EdgeS000G026082F03LogY ^ 2) 3 3 = q11EdgeS000G026082F03LogH3 := by
  have hBridge1 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt2 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge6 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge8 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogH3 = N3.frac (2763892982449625996947901148206772420800332165840559) (19319432781198314174127751959753297214799190835111413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F03LogH4 = N3.frac (58167391823819738845021844) (522715962933521874999595971) := rfl
  have hInt19 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522715962933521874999595971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2759918968742616310589678851393328173542741547873059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9760042973528081550625 : Int) * (58167391823819738845021844 : Int) * (2759918968742616310589678851393328173542741547873059 : Int) = (567716243858526622603185259063463893941516852500 : Int) * 5279959221550726010096929 * 522715962933521874999595971 := rfl
  have hBridge23 : ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH4) = N3.frac (567716243858526622603185259063463893941516852500) (2759918968742616310589678851393328173542741547873059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2759918968742616310589678851393328173542741547873059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19319432781198314174127751959753297214799190835111413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2759918968742616310589678851393328173542741547873059 + (567716243858526622603185259063463893941516852500 : Int) * 7) * (19319432781198314174127751959753297214799190835111413 : Int) = (2763892982449625996947901148206772420800332165840559 : Int) * 7 * 2759918968742616310589678851393328173542741547873059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH4)) = N3.frac (2763892982449625996947901148206772420800332165840559) (19319432781198314174127751959753297214799190835111413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19319432781198314174127751959753297214799190835111413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19319432781198314174127751959753297214799190835111413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2763892982449625996947901148206772420800332165840559 : Int) * 19319432781198314174127751959753297214799190835111413 = (2763892982449625996947901148206772420800332165840559 : Int) * 19319432781198314174127751959753297214799190835111413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH4)) = q11EdgeS000G026082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 3 2 q11EdgeS000G026082F03LogH4 q11EdgeS000G026082F03LogH3 q11EdgeS000G026082F03LogH4_exact hBridge32
theorem q11EdgeS000G026082F03LogH2_exact : hsum (q11EdgeS000G026082F03LogY ^ 2) 2 4 = q11EdgeS000G026082F03LogH2 := by
  have hBridge1 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt2 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge6 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge8 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogH2 = N3.frac (102140695839632133713415602658073204475442881798889498011871990425674828147552) (510029086341087142431329937378964179880406240711712971486360100777043220753385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F03LogH3 = N3.frac (2763892982449625996947901148206772420800332165840559) (19319432781198314174127751959753297214799190835111413) := rfl
  have hInt19 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19319432781198314174127751959753297214799190835111413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102005817268217428486265987475792835976081248142342594297272020155408644150677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9760042973528081550625 : Int) * (2763892982449625996947901148206772420800332165840559 : Int) * (102005817268217428486265987475792835976081248142342594297272020155408644150677 : Int) = (26975714282941045429923036456073699872326731309380742919994054053236799375 : Int) * 5279959221550726010096929 * 19319432781198314174127751959753297214799190835111413 := rfl
  have hBridge23 : ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH3) = N3.frac (26975714282941045429923036456073699872326731309380742919994054053236799375) (102005817268217428486265987475792835976081248142342594297272020155408644150677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102005817268217428486265987475792835976081248142342594297272020155408644150677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510029086341087142431329937378964179880406240711712971486360100777043220753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102005817268217428486265987475792835976081248142342594297272020155408644150677 + (26975714282941045429923036456073699872326731309380742919994054053236799375 : Int) * 5) * (510029086341087142431329937378964179880406240711712971486360100777043220753385 : Int) = (102140695839632133713415602658073204475442881798889498011871990425674828147552 : Int) * 5 * 102005817268217428486265987475792835976081248142342594297272020155408644150677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH3)) = N3.frac (102140695839632133713415602658073204475442881798889498011871990425674828147552) (510029086341087142431329937378964179880406240711712971486360100777043220753385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510029086341087142431329937378964179880406240711712971486360100777043220753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510029086341087142431329937378964179880406240711712971486360100777043220753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102140695839632133713415602658073204475442881798889498011871990425674828147552 : Int) * 510029086341087142431329937378964179880406240711712971486360100777043220753385 = (102140695839632133713415602658073204475442881798889498011871990425674828147552 : Int) * 510029086341087142431329937378964179880406240711712971486360100777043220753385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH3)) = q11EdgeS000G026082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 2 3 q11EdgeS000G026082F03LogH3 q11EdgeS000G026082F03LogH2 q11EdgeS000G026082F03LogH3_exact hBridge32
theorem q11EdgeS000G026082F03LogH1_exact : hsum (q11EdgeS000G026082F03LogY ^ 2) 1 5 = q11EdgeS000G026082F03LogH1 := by
  have hBridge1 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt2 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge6 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge8 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogH1 = N3.frac (179728231361862473618309098386469006671925162396506223897046064394722627811435765836653386290508554311) (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F03LogH2 = N3.frac (102140695839632133713415602658073204475442881798889498011871990425674828147552) (510029086341087142431329937378964179880406240711712971486360100777043220753385) := rfl
  have hInt19 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510029086341087142431329937378964179880406240711712971486360100777043220753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9760042973528081550625 : Int) * (102140695839632133713415602658073204475442881798889498011871990425674828147552 : Int) * (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 : Int) = (199379516148174111719105554410489070375376523811655122205648969248553620121498604362457131291564000 : Int) * 5279959221550726010096929 * 510029086341087142431329937378964179880406240711712971486360100777043220753385 := rfl
  have hBridge23 : ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH2) = N3.frac (199379516148174111719105554410489070375376523811655122205648969248553620121498604362457131291564000) (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 + (199379516148174111719105554410489070375376523811655122205648969248553620121498604362457131291564000 : Int) * 3) * (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 : Int) = (179728231361862473618309098386469006671925162396506223897046064394722627811435765836653386290508554311 : Int) * 3 * 538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH2)) = N3.frac (179728231361862473618309098386469006671925162396506223897046064394722627811435765836653386290508554311) (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179728231361862473618309098386469006671925162396506223897046064394722627811435765836653386290508554311 : Int) * 538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 = (179728231361862473618309098386469006671925162396506223897046064394722627811435765836653386290508554311 : Int) * 538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH2)) = q11EdgeS000G026082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 1 4 q11EdgeS000G026082F03LogH2 q11EdgeS000G026082F03LogH1 q11EdgeS000G026082F03LogH2_exact hBridge32
theorem q11EdgeS000G026082F03LogH0_exact : hsum (q11EdgeS000G026082F03LogY ^ 2) 0 6 = q11EdgeS000G026082F03LogH0 := by
  have hBridge1 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt2 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge6 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge8 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F03LogH0 = N3.frac (2845469205773227855075884956993546550941205219664824030006593604766337049258872254482541039963238193820909602285661678200059132) (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F03LogH1 = N3.frac (179728231361862473618309098386469006671925162396506223897046064394722627811435765836653386290508554311) (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933) := rfl
  have hInt19 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9760042973528081550625 : Int) * (179728231361862473618309098386469006671925162396506223897046064394722627811435765836653386290508554311 : Int) * (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 : Int) = (1754155261647975218939436690405177289917085536191718120709431064051033597897716742756340098031936872792413280683379908494375 : Int) * 5279959221550726010096929 * 538586555537142898519769978496175552804649357618083706324521246276422222573942801696872787477650970933 := rfl
  have hBridge23 : ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH1) = N3.frac (1754155261647975218939436690405177289917085536191718120709431064051033597897716742756340098031936872792413280683379908494375) (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 + (1754155261647975218939436690405177289917085536191718120709431064051033597897716742756340098031936872792413280683379908494375 : Int) * 1) * (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 : Int) = (2845469205773227855075884956993546550941205219664824030006593604766337049258872254482541039963238193820909602285661678200059132 : Int) * 1 * 2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH1)) = N3.frac (2845469205773227855075884956993546550941205219664824030006593604766337049258872254482541039963238193820909602285661678200059132) (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2845469205773227855075884956993546550941205219664824030006593604766337049258872254482541039963238193820909602285661678200059132 : Int) * 2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 = (2845469205773227855075884956993546550941205219664824030006593604766337049258872254482541039963238193820909602285661678200059132 : Int) * 2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F03LogY ^ 2) * q11EdgeS000G026082F03LogH1)) = q11EdgeS000G026082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 0 5 q11EdgeS000G026082F03LogH1 q11EdgeS000G026082F03LogH0 q11EdgeS000G026082F03LogH1_exact hBridge32
theorem q11EdgeS000G026082F03LogP0_exact : (q11EdgeS000G026082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F03LogP0 := by
  have hBridge1 : q11EdgeS000G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082F03LogP1_exact : (q11EdgeS000G026082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F03LogP1 := by
  have hBridge1 : q11EdgeS000G026082F03LogP1 = N3.frac (9760042973528081550625) (5279959221550726010096929) := rfl
  have hBridge2 : q11EdgeS000G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt4 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge8 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge10 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9760042973528081550625 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 1 * 5279959221550726010096929 := rfl
  have hBridge15 : (q11EdgeS000G026082F03LogP0 * (q11EdgeS000G026082F03LogY ^ 2)) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9760042973528081550625 : Int) * 5279959221550726010096929 = (9760042973528081550625 : Int) * 5279959221550726010096929 := rfl
  have hBridge19 : (q11EdgeS000G026082F03LogP0 * (q11EdgeS000G026082F03LogY ^ 2)) = q11EdgeS000G026082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 0 q11EdgeS000G026082F03LogP0 q11EdgeS000G026082F03LogP1 q11EdgeS000G026082F03LogP0_exact hBridge19
theorem q11EdgeS000G026082F03LogP2_exact : (q11EdgeS000G026082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F03LogP2 := by
  have hBridge1 : q11EdgeS000G026082F03LogP2 = N3.frac (95258438845114875983975820140360504437890625) (27877969381238548591814937892861900742855975231041) := rfl
  have hBridge2 : q11EdgeS000G026082F03LogP1 = N3.frac (9760042973528081550625) (5279959221550726010096929) := rfl
  have hBridge3 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt4 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge8 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge10 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge9.trans hBridge8
  have hInt11 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27877969381238548591814937892861900742855975231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9760042973528081550625 : Int) * (9760042973528081550625 : Int) * (27877969381238548591814937892861900742855975231041 : Int) = (95258438845114875983975820140360504437890625 : Int) * 5279959221550726010096929 * 5279959221550726010096929 := rfl
  have hBridge15 : (q11EdgeS000G026082F03LogP1 * (q11EdgeS000G026082F03LogY ^ 2)) = N3.frac (95258438845114875983975820140360504437890625) (27877969381238548591814937892861900742855975231041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27877969381238548591814937892861900742855975231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27877969381238548591814937892861900742855975231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95258438845114875983975820140360504437890625 : Int) * 27877969381238548591814937892861900742855975231041 = (95258438845114875983975820140360504437890625 : Int) * 27877969381238548591814937892861900742855975231041 := rfl
  have hBridge19 : (q11EdgeS000G026082F03LogP1 * (q11EdgeS000G026082F03LogY ^ 2)) = q11EdgeS000G026082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 1 q11EdgeS000G026082F03LogP1 q11EdgeS000G026082F03LogP2 q11EdgeS000G026082F03LogP1_exact hBridge19
theorem q11EdgeS000G026082F03LogP3_exact : (q11EdgeS000G026082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F03LogP3 := by
  have hBridge1 : q11EdgeS000G026082F03LogP3 = N3.frac (929726456719517904820614661878709938777997389803896600254150390625) (147194541512579261884943704871273933587418828488228851799815324899579573089) := rfl
  have hBridge2 : q11EdgeS000G026082F03LogP2 = N3.frac (95258438845114875983975820140360504437890625) (27877969381238548591814937892861900742855975231041) := rfl
  have hBridge3 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt4 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge8 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge10 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge9.trans hBridge8
  have hInt11 : (27877969381238548591814937892861900742855975231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147194541512579261884943704871273933587418828488228851799815324899579573089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95258438845114875983975820140360504437890625 : Int) * (9760042973528081550625 : Int) * (147194541512579261884943704871273933587418828488228851799815324899579573089 : Int) = (929726456719517904820614661878709938777997389803896600254150390625 : Int) * 27877969381238548591814937892861900742855975231041 * 5279959221550726010096929 := rfl
  have hBridge15 : (q11EdgeS000G026082F03LogP2 * (q11EdgeS000G026082F03LogY ^ 2)) = N3.frac (929726456719517904820614661878709938777997389803896600254150390625) (147194541512579261884943704871273933587418828488228851799815324899579573089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147194541512579261884943704871273933587418828488228851799815324899579573089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147194541512579261884943704871273933587418828488228851799815324899579573089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (929726456719517904820614661878709938777997389803896600254150390625 : Int) * 147194541512579261884943704871273933587418828488228851799815324899579573089 = (929726456719517904820614661878709938777997389803896600254150390625 : Int) * 147194541512579261884943704871273933587418828488228851799815324899579573089 := rfl
  have hBridge19 : (q11EdgeS000G026082F03LogP2 * (q11EdgeS000G026082F03LogY ^ 2)) = q11EdgeS000G026082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 2 q11EdgeS000G026082F03LogP2 q11EdgeS000G026082F03LogP3 q11EdgeS000G026082F03LogP2_exact hBridge19
theorem q11EdgeS000G026082F03LogP4_exact : (q11EdgeS000G026082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F03LogP4 := by
  have hBridge1 : q11EdgeS000G026082F03LogP4 = N3.frac (9074170171208490747813652922090195269385972851512346540568954815434113835498199462890625) (777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681) := rfl
  have hBridge2 : q11EdgeS000G026082F03LogP3 = N3.frac (929726456719517904820614661878709938777997389803896600254150390625) (147194541512579261884943704871273933587418828488228851799815324899579573089) := rfl
  have hBridge3 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt4 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge8 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge10 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge9.trans hBridge8
  have hInt11 : (147194541512579261884943704871273933587418828488228851799815324899579573089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (929726456719517904820614661878709938777997389803896600254150390625 : Int) * (9760042973528081550625 : Int) * (777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681 : Int) = (9074170171208490747813652922090195269385972851512346540568954815434113835498199462890625 : Int) * 147194541512579261884943704871273933587418828488228851799815324899579573089 * 5279959221550726010096929 := rfl
  have hBridge15 : (q11EdgeS000G026082F03LogP3 * (q11EdgeS000G026082F03LogY ^ 2)) = N3.frac (9074170171208490747813652922090195269385972851512346540568954815434113835498199462890625) (777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9074170171208490747813652922090195269385972851512346540568954815434113835498199462890625 : Int) * 777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681 = (9074170171208490747813652922090195269385972851512346540568954815434113835498199462890625 : Int) * 777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681 := rfl
  have hBridge19 : (q11EdgeS000G026082F03LogP3 * (q11EdgeS000G026082F03LogY ^ 2)) = q11EdgeS000G026082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 3 q11EdgeS000G026082F03LogP3 q11EdgeS000G026082F03LogP4 q11EdgeS000G026082F03LogP3_exact hBridge19
theorem q11EdgeS000G026082F03LogP5_exact : (q11EdgeS000G026082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F03LogP5 := by
  have hBridge1 : q11EdgeS000G026082F03LogP5 = N3.frac (88564290820101538895781059839978726474811358988138234411071679705808242813306287138710674140586948394775390625) (4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649) := rfl
  have hBridge2 : q11EdgeS000G026082F03LogP4 = N3.frac (9074170171208490747813652922090195269385972851512346540568954815434113835498199462890625) (777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681) := rfl
  have hBridge3 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt4 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge8 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge10 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge9.trans hBridge8
  have hInt11 : (777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9074170171208490747813652922090195269385972851512346540568954815434113835498199462890625 : Int) * (9760042973528081550625 : Int) * (4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649 : Int) = (88564290820101538895781059839978726474811358988138234411071679705808242813306287138710674140586948394775390625 : Int) * 777181176821274023838051917021898344595453618496513284739568897945775212949412412260999693329943681 * 5279959221550726010096929 := rfl
  have hBridge15 : (q11EdgeS000G026082F03LogP4 * (q11EdgeS000G026082F03LogY ^ 2)) = N3.frac (88564290820101538895781059839978726474811358988138234411071679705808242813306287138710674140586948394775390625) (4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88564290820101538895781059839978726474811358988138234411071679705808242813306287138710674140586948394775390625 : Int) * 4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649 = (88564290820101538895781059839978726474811358988138234411071679705808242813306287138710674140586948394775390625 : Int) * 4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649 := rfl
  have hBridge19 : (q11EdgeS000G026082F03LogP4 * (q11EdgeS000G026082F03LogY ^ 2)) = q11EdgeS000G026082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 4 q11EdgeS000G026082F03LogP4 q11EdgeS000G026082F03LogP5 q11EdgeS000G026082F03LogP4_exact hBridge19
theorem q11EdgeS000G026082F03LogP6_exact : (q11EdgeS000G026082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F03LogP6 := by
  have hBridge1 : q11EdgeS000G026082F03LogP6 = N3.frac (864391284324229599872536786017709686150773546036590087575226510721628913842554339368650687921200287039341426138811171054840087890625) (21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921) := rfl
  have hBridge2 : q11EdgeS000G026082F03LogP5 = N3.frac (88564290820101538895781059839978726474811358988138234411071679705808242813306287138710674140586948394775390625) (4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649) := rfl
  have hBridge3 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hInt4 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge8 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge10 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge9.trans hBridge8
  have hInt11 : (4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88564290820101538895781059839978726474811358988138234411071679705808242813306287138710674140586948394775390625 : Int) * (9760042973528081550625 : Int) * (21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921 : Int) = (864391284324229599872536786017709686150773546036590087575226510721628913842554339368650687921200287039341426138811171054840087890625 : Int) * 4103484921373131139764712150509583511762320539868156294207625070277468998067784325742835064740557369333502437236620921055649 * 5279959221550726010096929 := rfl
  have hBridge15 : (q11EdgeS000G026082F03LogP5 * (q11EdgeS000G026082F03LogY ^ 2)) = N3.frac (864391284324229599872536786017709686150773546036590087575226510721628913842554339368650687921200287039341426138811171054840087890625) (21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (864391284324229599872536786017709686150773546036590087575226510721628913842554339368650687921200287039341426138811171054840087890625 : Int) * 21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921 = (864391284324229599872536786017709686150773546036590087575226510721628913842554339368650687921200287039341426138811171054840087890625 : Int) * 21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921 := rfl
  have hBridge19 : (q11EdgeS000G026082F03LogP5 * (q11EdgeS000G026082F03LogY ^ 2)) = q11EdgeS000G026082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03LogY ^ 2) 5 q11EdgeS000G026082F03LogP5 q11EdgeS000G026082F03LogP6 q11EdgeS000G026082F03LogP5_exact hBridge19
def q11EdgeS000G026082F03LogPositive : QI := ⟨((976305161111 : Rat) / 274877906944), ((1952610322223 : Rat) / 549755813888)⟩
theorem q11EdgeS000G026082F03LogPositive_exact : logPos q11EdgeS000G026082F03LogArgument q11EdgeS000G026082F03LogK = q11EdgeS000G026082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082F03LogArgument q11EdgeS000G026082F03LogK q11EdgeS000G026082F03LogDown q11EdgeS000G026082F03LogUp q11EdgeS000G026082F03LogY q11EdgeS000G026082F03LogH0 q11EdgeS000G026082F03LogP6 q11EdgeS000G026082F03LogPositive
    q11EdgeS000G026082F03LogDown_exact q11EdgeS000G026082F03LogUp_exact q11EdgeS000G026082F03LogY_exact q11EdgeS000G026082F03LogH0_exact q11EdgeS000G026082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F03LogDown = N3.frac (1198304557551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082F03LogUp = N3.frac (74894034847) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G026082F03LogY = N3.frac (98792929775) (2297816185327) := rfl
  have hBridge7 : q11EdgeS000G026082F03LogH0 = N3.frac (2845469205773227855075884956993546550941205219664824030006593604766337049258872254482541039963238193820909602285661678200059132) (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757) := rfl
  have hBridge8 : q11EdgeS000G026082F03LogP6 = N3.frac (864391284324229599872536786017709686150773546036590087575226510721628913842554339368650687921200287039341426138811171054840087890625) (21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198304557551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198304557550 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297816185327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297816185326 rfl
  have hInt15 : (0 : Int) * 2297816185327 ≤ (98792929775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98792929775 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G026082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98792929775 : Int) * (2845469205773227855075884956993546550941205219664824030006593604766337049258872254482541039963238193820909602285661678200059132 : Int) * (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 : Int) = (281112239422879524061585779852242339535327947420210409434173894782644841391412482432789605924643659463746961265230553663827090228523455300 : Int) * 2297816185327 * 2843715050511579879856945520303141373651288134128632311885884173702286015660974537739784699865206256948117189004978298291564757 := rfl
  have hBridge21 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0) = N3.frac (281112239422879524061585779852242339535327947420210409434173894782644841391412482432789605924643659463746961265230553663827090228523455300) (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (281112239422879524061585779852242339535327947420210409434173894782644841391412482432789605924643659463746961265230553663827090228523455300 : Int) * (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 : Int) = (562224478845759048123171559704484679070655894840420818868347789565289682782824964865579211849287318927493922530461107327654180457046910600 : Int) * 1 * 6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) = N3.frac (562224478845759048123171559704484679070655894840420818868347789565289682782824964865579211849287318927493922530461107327654180457046910600) (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49785020979880738841416362836222767807713665357158418367512527607858387314022443398735194487763422178652941996479110419140201926176097942899891229441220103013167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98792929775 : Int) * (864391284324229599872536786017709686150773546036590087575226510721628913842554339368650687921200287039341426138811171054840087890625 : Int) * (49785020979880738841416362836222767807713665357158418367512527607858387314022443398735194487763422178652941996479110419140201926176097942899891229441220103013167 : Int) = (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375 : Int) * 2297816185327 * 21666233051098419621283666613246963801493942473065964229344984487896527452860760018386643038529641963094514922892844032846013715163839990987493001921 := rfl
  have hBridge31 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) = N3.frac (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375) (49785020979880738841416362836222767807713665357158418367512527607858387314022443398735194487763422178652941996479110419140201926176097942899891229441220103013167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297816185327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98792929775 : Int) * (98792929775 : Int) * (5279959221550726010096929 : Int) = (9760042973528081550625 : Int) * 2297816185327 * 2297816185327 := rfl
  have hBridge36 : (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) = N3.frac (9760042973528081550625) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G026082F03LogY ^ 2) = (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogY) := pow_two q11EdgeS000G026082F03LogY
  have hBridge38 : (q11EdgeS000G026082F03LogY ^ 2) = N3.frac (9760042973528081550625) (5279959221550726010096929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5279959221550726010096929 - (9760042973528081550625 : Int) * 1) * (5279959221550726010096929 : Int) = (5270199178577197928546304 : Int) * 1 * 5279959221550726010096929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2)) = N3.frac (5270199178577197928546304) (5279959221550726010096929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49785020979880738841416362836222767807713665357158418367512527607858387314022443398735194487763422178652941996479110419140201926176097942899891229441220103013167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5279959221550726010096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49692993006971712669176789159645566072387860629442505910480327826185031897106602065676051907993645424871409796953167951094745981366281065641940553443476653473792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5270199178577197928546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375 : Int) * 5279959221550726010096929 * (49692993006971712669176789159645566072387860629442505910480327826185031897106602065676051907993645424871409796953167951094745981366281065641940553443476653473792 : Int) = (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375 : Int) * 49785020979880738841416362836222767807713665357158418367512527607858387314022443398735194487763422178652941996479110419140201926176097942899891229441220103013167 * (5270199178577197928546304 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))) = N3.frac (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375) (49692993006971712669176789159645566072387860629442505910480327826185031897106602065676051907993645424871409796953167951094745981366281065641940553443476653473792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49692993006971712669176789159645566072387860629442505910480327826185031897106602065676051907993645424871409796953167951094745981366281065641940553443476653473792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375 : Int) * (24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896 : Int) = (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375 : Int) * 1 * 49692993006971712669176789159645566072387860629442505910480327826185031897106602065676051907993645424871409796953167951094745981366281065641940553443476653473792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2)))) = N3.frac (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375) (24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G026082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G026082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G026082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G026082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((74894034847 : Int) * 1099511627776 - (1198304557551 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G026082F03LogUp - q11EdgeS000G026082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198304557551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198304557551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198304557551 : Int) = (1 : Int) * 1099511627776 * (1198304557551 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G026082F03LogUp - q11EdgeS000G026082F03LogDown) / q11EdgeS000G026082F03LogDown) = N3.frac (1) (1198304557551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((562224478845759048123171559704484679070655894840420818868347789565289682782824964865579211849287318927493922530461107327654180457046910600 : Int) * 24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896 - (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375 : Int) * 6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539) * (1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992 : Int) = (164613054810495133911894037019779472202597267324809934094013869792631436762485362879837715387571033703821932915645594644990994675344990762036621728139649618184925 : Int) * 6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 * 24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) = N3.frac (164613054810495133911894037019779472202597267324809934094013869792631436762485362879837715387571033703821932915645594644990994675344990762036621728139649618184925) (1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G026082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((164613054810495133911894037019779472202597267324809934094013869792631436762485362879837715387571033703821932915645594644990994675344990762036621728139649618184925 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992) * (182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 : Int) = (648039862547992991286409120667724148177960960414619337181745506825879507799599761459673037808629371264584735580769096973440476237963055974685453462542655847965147351199192404557 : Int) * 1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) + ((q11EdgeS000G026082F03LogK : Rat) * L2.lo)) = N3.frac (648039862547992991286409120667724148177960960414619337181745506825879507799599761459673037808629371264584735580769096973440476237963055974685453462542655847965147351199192404557) (182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (637726743589470312587768794215451431262310878077845492517830873769374576012868059842842666152585116285849759060898988705715906760867273675738237102524617052913664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((562224478845759048123171559704484679070655894840420818868347789565289682782824964865579211849287318927493922530461107327654180457046910600 : Int) * 24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896 + (85395747450365673191183875652151794930230660995520574102280452703440169858856996255868625248304580691187500174779921424006329476833343505859375 : Int) * 6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539) * (637726743589470312587768794215451431262310878077845492517830873769374576012868059842842666152585116285849759060898988705715906760867273675738237102524617052913664 : Int) = (54871018270165049020946381458697714548304705918728784449845221034266616171225026403207957883849485702530073718183673695955340530484296686337120386824849840176225 : Int) * 6534334469523495599372931521929025539858189649883193418025415293355148303085598292812509275606547852434574828194377500192743251151533720539 * 24846496503485856334588394579822783036193930314721252955240163913092515948553301032838025953996822712435704898476583975547372990683140532820970276721738326736896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) = N3.frac (54871018270165049020946381458697714548304705918728784449845221034266616171225026403207957883849485702530073718183673695955340530484296686337120386824849840176225) (637726743589470312587768794215451431262310878077845492517830873769374576012868059842842666152585116285849759060898988705715906760867273675738237102524617052913664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (637726743589470312587768794215451431262310878077845492517830873769374576012868059842842666152585116285849759060898988705715906760867273675738237102524617052913664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198304557551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54871018270165049020946381458697714548304705918728784449845221034266616171225026403207957883849485702530073718183673695955340530484296686337120386824849840176225 : Int) * 1198304557551 + (1 : Int) * 637726743589470312587768794215451431262310878077845492517830873769374576012868059842842666152585116285849759060898988705715906760867273675738237102524617052913664) * (1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992 : Int) = (164613054812091719669287723067102944689925043069713232298457348774648331533438484469000658180969152386434055385429771402063905045712435144748352544365391603660067 : Int) * 637726743589470312587768794215451431262310878077845492517830873769374576012868059842842666152585116285849759060898988705715906760867273675738237102524617052913664 * 1198304557551 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) + ((q11EdgeS000G026082F03LogUp - q11EdgeS000G026082F03LogDown) / q11EdgeS000G026082F03LogDown)) = N3.frac (164613054812091719669287723067102944689925043069713232298457348774648331533438484469000658180969152386434055385429771402063905045712435144748352544365391603660067) (1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G026082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((164613054812091719669287723067102944689925043069713232298457348774648331533438484469000658180969152386434055385429771402063905045712435144748352544365391603660067 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992) * (182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 : Int) = (648039862548145253570398033936878270261257193368466752120994368344089401708932092611225577770786729394110374395892936685713182914091532042542954436972620971200012116036254215603 : Int) * 1913180230768410937763306382646354293786932634233536477553492621308123728038604179528527998457755348857549277182696966117147720282601821027214711307573851158740992 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) + ((q11EdgeS000G026082F03LogUp - q11EdgeS000G026082F03LogDown) / q11EdgeS000G026082F03LogDown)) + ((q11EdgeS000G026082F03LogK : Rat) * L2.hi)) = N3.frac (648039862548145253570398033936878270261257193368466752120994368344089401708932092611225577770786729394110374395892936685713182914091532042542954436972620971200012116036254215603) (182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905220644444 : Int) * 182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 ≤ (648039862547992991286409120667724148177960960414619337181745506825879507799599761459673037808629371264584735580769096973440476237963055974685453462542655847965147351199192404557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145857468707205804310146920686677503326723668923742797861969302774491138286595467289437944720414351012554519360587035384140377505814891263188874527902320747918786351082590175232 rfl
  have hInt114 : (648039862547992991286409120667724148177960960414619337181745506825879507799599761459673037808629371264584735580769096973440476237963055974685453462542655847965147351199192404557 : Int) * 1099511627776 < ((3905220644444 : Int)+1) * 182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36597616166795788112653752096826438570376077230425948852955759529826691612105645412791364214536987646498260522101197621111289543841196710140165170467072711281213648917409824767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) + ((q11EdgeS000G026082F03LogK : Rat) * L2.lo))) = N3.frac (3905220644444) 1099511627776 := root129_rdn_cert (3905220644444 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905220644446 : Int)-1) * 182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 < (648039862548145253570398033936878270261257193368466752120994368344089401708932092611225577770786729394110374395892936685713182914091532042542954436972620971200012116036254215603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130816535550745822792280630328442916123287804552789929788811358348432890176100117966134913435984792696562668542174004266291873532419532496856941188407523629944065627396587388927 rfl
  have hInt118 : (648039862548145253570398033936878270261257193368466752120994368344089401708932092611225577770786729394110374395892936685713182914091532042542954436972620971200012116036254215603 : Int) * 1099511627776 ≤ (3905220644446 : Int) * 182455084874001592422800672783503941897099746154168746714925062304317829898701112702229308934951338659052779882688233005251667049656087973329039698369393459200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51638549323255769630520042455061025773811941601378816926113703955884939722600994736094395498966545962490111340514228738959793517236555476472098509961869829255934372603412611072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) + ((q11EdgeS000G026082F03LogUp - q11EdgeS000G026082F03LogDown) / q11EdgeS000G026082F03LogDown)) + ((q11EdgeS000G026082F03LogK : Rat) * L2.hi))) = N3.frac (3905220644446) 1099511627776 := root129_rup_cert (3905220644446 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G026082F03LogPositive.lo = N3.frac (976305161111) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G026082F03LogPositive.hi = N3.frac (1952610322223) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905220644444 : Int) * 274877906944 = (976305161111 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) + ((q11EdgeS000G026082F03LogK : Rat) * L2.lo))) = q11EdgeS000G026082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905220644446 : Int) * 549755813888 = (1952610322223 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F03LogY * q11EdgeS000G026082F03LogP6) / ((1 : Rat) - (q11EdgeS000G026082F03LogY ^ 2))))) + ((q11EdgeS000G026082F03LogUp - q11EdgeS000G026082F03LogDown) / q11EdgeS000G026082F03LogDown)) + ((q11EdgeS000G026082F03LogK : Rat) * L2.hi))) = q11EdgeS000G026082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G026082F03LogValue : QI := ⟨((976305161111 : Rat) / 274877906944), ((1952610322223 : Rat) / 549755813888)⟩
theorem q11EdgeS000G026082F03LogValue_exact : logI q11EdgeS000G026082F03LogArgument = q11EdgeS000G026082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082F03LogArgument q11EdgeS000G026082F03LogK q11EdgeS000G026082F03LogPositive q11EdgeS000G026082F03LogValue q11EdgeS000G026082F03LogK_exact q11EdgeS000G026082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F03LogArgument = N3.frac (1396163263767637706436534448573897253425161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (1396163263767637706436534448573897253425161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1396163263767637706436534448573897253425160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F03LogPositive.lo = N3.frac (976305161111) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G026082F03LogPositive.hi = N3.frac (1952610322223) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G026082F03LogValue.lo = N3.frac (976305161111) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G026082F03LogValue.hi = N3.frac (1952610322223) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (976305161111 : Int) * 274877906944 = (976305161111 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G026082F03LogPositive.lo = q11EdgeS000G026082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952610322223 : Int) * 549755813888 = (1952610322223 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G026082F03LogPositive.hi = q11EdgeS000G026082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082F03AtanMagnitude : Rat := ((393852282392627738623 : Rat) / 3103414870000000000)
def q11EdgeS000G026082F03AtanReduced : Rat := ((3103414870000000000 : Rat) / 393852282392627738623)
def q11EdgeS000G026082F03AtanRatio : Rat := ((3103414870000000000 : Rat) / 393852282392627738623)
def q11EdgeS000G026082F03AtanDown : Rat := ((8663757677 : Rat) / 1099511627776)
def q11EdgeS000G026082F03AtanUp : Rat := ((4331878839 : Rat) / 549755813888)
def q11EdgeS000G026082F03AtanIndex : Nat := 0
theorem q11EdgeS000G026082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082F03AtanArgument = q11EdgeS000G026082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082F03AtanArgument = N3.frac (393852282392627738623) (3103414870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt5 : (0 : Int) * 3103414870000000000 ≤ (393852282392627738623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393852282392627738623 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082F03AtanMagnitude = N3.frac (393852282392627738623) (3103414870000000000) := rfl
  have hInt8 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (393852282392627738623 : Int) * 3103414870000000000 = (393852282392627738623 : Int) * 3103414870000000000 := rfl
  have hBridge11 : q11EdgeS000G026082F03AtanArgument = q11EdgeS000G026082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082F03AtanMagnitude = q11EdgeS000G026082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G026082F03AtanMagnitude = N3.frac (393852282392627738623) (3103414870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt5 : (1 : Int) * 3103414870000000000 < (393852282392627738623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390748867522627738622 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3103414870000000000 * (393852282392627738623 : Int) = (3103414870000000000 : Int) * 1 * (393852282392627738623 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082F03AtanMagnitude) = N3.frac (3103414870000000000) (393852282392627738623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082F03AtanReduced = N3.frac (3103414870000000000) (393852282392627738623) := rfl
  have hInt14 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3103414870000000000 : Int) * 393852282392627738623 = (3103414870000000000 : Int) * 393852282392627738623 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082F03AtanMagnitude) = q11EdgeS000G026082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082F03AtanIndex_exact : atIdx q11EdgeS000G026082F03AtanReduced = q11EdgeS000G026082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G026082F03AtanReduced = N3.frac (3103414870000000000) (393852282392627738623) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (393852282392627738623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393852282392627738622 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3103414870000000000 : Int) * 8 < (1 : Int) * 393852282392627738623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369024963432627738622 rfl
  have hBridge13 : q11EdgeS000G026082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082F03AtanIndex]
theorem q11EdgeS000G026082F03AtanRatio_exact : (q11EdgeS000G026082F03AtanReduced - (q11EdgeS000G026082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082F03AtanReduced * ((q11EdgeS000G026082F03AtanIndex : Rat) / 4)) = q11EdgeS000G026082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G026082F03AtanReduced = N3.frac (3103414870000000000) (393852282392627738623) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3103414870000000000 : Int) * 1 - (0 : Int) * 393852282392627738623) * (393852282392627738623 : Int) = (3103414870000000000 : Int) * 393852282392627738623 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082F03AtanReduced - ((q11EdgeS000G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3103414870000000000) (393852282392627738623) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3103414870000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 393852282392627738623 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082F03AtanReduced * ((q11EdgeS000G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082F03AtanReduced * ((q11EdgeS000G026082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3103414870000000000 : Int) * 1 * (393852282392627738623 : Int) = (3103414870000000000 : Int) * 393852282392627738623 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F03AtanReduced - ((q11EdgeS000G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F03AtanReduced * ((q11EdgeS000G026082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3103414870000000000) (393852282392627738623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082F03AtanRatio = N3.frac (3103414870000000000) (393852282392627738623) := rfl
  have hInt35 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (393852282392627738623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3103414870000000000 : Int) * 393852282392627738623 = (3103414870000000000 : Int) * 393852282392627738623 := rfl
  have hBridge38 : ((q11EdgeS000G026082F03AtanReduced - ((q11EdgeS000G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F03AtanReduced * ((q11EdgeS000G026082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082F03AtanDown_exact : rdn q11EdgeS000G026082F03AtanRatio = q11EdgeS000G026082F03AtanDown := by
  have hBridge1 : q11EdgeS000G026082F03AtanRatio = N3.frac (3103414870000000000) (393852282392627738623) := rfl
  have hInt2 : 0 < (393852282392627738623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8663757677 : Int) * 393852282392627738623 ≤ (3103414870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194842930421834341229 rfl
  have hInt4 : (3103414870000000000 : Int) * 1099511627776 < ((8663757677 : Int)+1) * 393852282392627738623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199009351970793397393 rfl
  have hBridge5 : (rdn q11EdgeS000G026082F03AtanRatio) = N3.frac (8663757677) 1099511627776 := root129_rdn_cert (8663757677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8663757677 : Int) * 1099511627776 = (8663757677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082F03AtanRatio) = q11EdgeS000G026082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082F03AtanUp_exact : rup q11EdgeS000G026082F03AtanRatio = q11EdgeS000G026082F03AtanUp := by
  have hBridge1 : q11EdgeS000G026082F03AtanRatio = N3.frac (3103414870000000000) (393852282392627738623) := rfl
  have hInt2 : 0 < (393852282392627738623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8663757678 : Int)-1) * 393852282392627738623 < (3103414870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194842930421834341228 rfl
  have hInt4 : (3103414870000000000 : Int) * 1099511627776 ≤ (8663757678 : Int) * 393852282392627738623 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199009351970793397394 rfl
  have hBridge5 : (rup q11EdgeS000G026082F03AtanRatio) = N3.frac (8663757678) 1099511627776 := root129_rup_cert (8663757678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F03AtanUp = N3.frac (4331878839) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8663757678 : Int) * 549755813888 = (4331878839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082F03AtanRatio) = q11EdgeS000G026082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082F03AtanH0 : Rat := ((8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G026082F03AtanH1 : Rat := ((2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G026082F03AtanH2 : Rat := ((1224370716354419834748186726067944780115702853999316406472964411522385952413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G026082F03AtanH3 : Rat := ((144681675253972822851524208946928750466558830289199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G026082F03AtanH4 : Rat := ((13297508469487148933840975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F03AtanP1 : Rat := ((75060697085776436329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082F03AtanP2 : Rat := ((5634108247002687201419319655302990996241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082F03AtanP3 : Rat := ((422900092476743589531233326417289721206169074369326414839289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082F03AtanP4 : Rat := ((31743175738943692976355885171195025704946256877793598807997568377513113676130081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082F03AtanP5 : Rat := ((2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082F03AtanP6 : Rat := ((178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082F03AtanH6_exact : hsum (-q11EdgeS000G026082F03AtanDown ^ 2) 6 0 = q11EdgeS000G026082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge8 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (-75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082F03AtanH5_exact : hsum (-q11EdgeS000G026082F03AtanDown ^ 2) 5 1 = q11EdgeS000G026082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge8 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (-75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-75060697085776436329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH6)) = q11EdgeS000G026082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F03AtanDown ^ 2) 5 0 q11EdgeS000G026082F03AtanH6 q11EdgeS000G026082F03AtanH5 q11EdgeS000G026082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0db82ded6925a557 : q11EdgeS000G026082F03AtanH4 = N3.frac (13297508469487148933840975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanH4_exact : hsum (-q11EdgeS000G026082F03AtanDown ^ 2) 4 2 = q11EdgeS000G026082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge8 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (-75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F03AtanH4 = N3.frac (13297508469487148933840975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0db82ded6925a557
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-75060697085776436329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-75060697085776436329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH5) = N3.frac (-75060697085776436329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-75060697085776436329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297508469487148933840975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH5)) = N3.frac (13297508469487148933840975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297508469487148933840975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297508469487148933840975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH5)) = q11EdgeS000G026082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F03AtanDown ^ 2) 4 1 q11EdgeS000G026082F03AtanH5 q11EdgeS000G026082F03AtanH4 q11EdgeS000G026082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_457a6ad359e030b8 : q11EdgeS000G026082F03AtanH3 = N3.frac (144681675253972822851524208946928750466558830289199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanH3_exact : hsum (-q11EdgeS000G026082F03AtanDown ^ 2) 3 3 = q11EdgeS000G026082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge8 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (-75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F03AtanH3 = N3.frac (144681675253972822851524208946928750466558830289199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_457a6ad359e030b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F03AtanH4 = N3.frac (13297508469487148933840975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0db82ded6925a557
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-75060697085776436329 : Int) * (13297508469487148933840975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-998120255223721520084213140466925625498780775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH4) = N3.frac (-998120255223721520084213140466925625498780775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-998120255223721520084213140466925625498780775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681675253972822851524208946928750466558830289199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH4)) = N3.frac (144681675253972822851524208946928750466558830289199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681675253972822851524208946928750466558830289199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681675253972822851524208946928750466558830289199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH4)) = q11EdgeS000G026082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F03AtanDown ^ 2) 3 2 q11EdgeS000G026082F03AtanH4 q11EdgeS000G026082F03AtanH3 q11EdgeS000G026082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6d0c236f5f8f4e20 : q11EdgeS000G026082F03AtanH2 = N3.frac (1224370716354419834748186726067944780115702853999316406472964411522385952413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanH2_exact : hsum (-q11EdgeS000G026082F03AtanDown ^ 2) 2 4 = q11EdgeS000G026082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge8 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (-75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F03AtanH2 = N3.frac (1224370716354419834748186726067944780115702853999316406472964411522385952413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d0c236f5f8f4e20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F03AtanH3 = N3.frac (144681675253972822851524208946928750466558830289199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_457a6ad359e030b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-75060697085776436329 : Int) * (144681675253972822851524208946928750466558830289199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-10859907400101130607688389379550270548697307097506301061737194679910471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH3) = N3.frac (-10859907400101130607688389379550270548697307097506301061737194679910471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-10859907400101130607688389379550270548697307097506301061737194679910471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224370716354419834748186726067944780115702853999316406472964411522385952413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH3)) = N3.frac (1224370716354419834748186726067944780115702853999316406472964411522385952413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224370716354419834748186726067944780115702853999316406472964411522385952413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224370716354419834748186726067944780115702853999316406472964411522385952413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH3)) = q11EdgeS000G026082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F03AtanDown ^ 2) 2 3 q11EdgeS000G026082F03AtanH3 q11EdgeS000G026082F03AtanH2 q11EdgeS000G026082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2702f3f50b1423cf : q11EdgeS000G026082F03AtanH1 = N3.frac (2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanH1_exact : hsum (-q11EdgeS000G026082F03AtanDown ^ 2) 1 5 = q11EdgeS000G026082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge8 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (-75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F03AtanH1 = N3.frac (2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2702f3f50b1423cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F03AtanH2 = N3.frac (1224370716354419834748186726067944780115702853999316406472964411522385952413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d0c236f5f8f4e20
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-75060697085776436329 : Int) * (1224370716354419834748186726067944780115702853999316406472964411522385952413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-91902119460974208621290727097820545009766426825560418102551967134418435995961504466317718411877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH2) = N3.frac (-91902119460974208621290727097820545009766426825560418102551967134418435995961504466317718411877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-91902119460974208621290727097820545009766426825560418102551967134418435995961504466317718411877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH2)) = N3.frac (2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH2)) = q11EdgeS000G026082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F03AtanDown ^ 2) 1 4 q11EdgeS000G026082F03AtanH2 q11EdgeS000G026082F03AtanH1 q11EdgeS000G026082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f62116ce67a323f : q11EdgeS000G026082F03AtanH0 = N3.frac (8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanH0_exact : hsum (-q11EdgeS000G026082F03AtanDown ^ 2) 0 6 = q11EdgeS000G026082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge8 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (-75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F03AtanH0 = N3.frac (8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f62116ce67a323f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F03AtanH1 = N3.frac (2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2702f3f50b1423cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-75060697085776436329 : Int) * (2466973124369190170957628779898734871821113956895108388870730505067529364840643873772054892693333403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-185172722407027262685436812674898298892900259721390549160650589859054773572548967502701759837794392045164530965198397587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH1) = N3.frac (-185172722407027262685436812674898298892900259721390549160650589859054773572548967502701759837794392045164530965198397587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-185172722407027262685436812674898298892900259721390549160650589859054773572548967502701759837794392045164530965198397587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH1)) = N3.frac (8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F03AtanDown ^ 2)) * q11EdgeS000G026082F03AtanH1)) = q11EdgeS000G026082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F03AtanDown ^ 2) 0 5 q11EdgeS000G026082F03AtanH1 q11EdgeS000G026082F03AtanH0 q11EdgeS000G026082F03AtanH1_exact hBridge33
theorem q11EdgeS000G026082F03AtanP0_exact : (q11EdgeS000G026082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_992dd3502a218f1e : q11EdgeS000G026082F03AtanP1 = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanP1_exact : (q11EdgeS000G026082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G026082F03AtanP1 = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_992dd3502a218f1e
  have hBridge2 : q11EdgeS000G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge10 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (75060697085776436329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F03AtanP0 * (q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75060697085776436329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (75060697085776436329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F03AtanP0 * (q11EdgeS000G026082F03AtanDown ^ 2)) = q11EdgeS000G026082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03AtanDown ^ 2) 0 q11EdgeS000G026082F03AtanP0 q11EdgeS000G026082F03AtanP1 q11EdgeS000G026082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd1a429cff354a42 : q11EdgeS000G026082F03AtanP2 = N3.frac (5634108247002687201419319655302990996241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanP2_exact : (q11EdgeS000G026082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G026082F03AtanP2 = N3.frac (5634108247002687201419319655302990996241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd1a429cff354a42
  have hBridge2 : q11EdgeS000G026082F03AtanP1 = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_992dd3502a218f1e
  have hBridge3 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge10 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75060697085776436329 : Int) * (75060697085776436329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5634108247002687201419319655302990996241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F03AtanP1 * (q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (5634108247002687201419319655302990996241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5634108247002687201419319655302990996241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5634108247002687201419319655302990996241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F03AtanP1 * (q11EdgeS000G026082F03AtanDown ^ 2)) = q11EdgeS000G026082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03AtanDown ^ 2) 1 q11EdgeS000G026082F03AtanP1 q11EdgeS000G026082F03AtanP2 q11EdgeS000G026082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ee9462c0599f95e5 : q11EdgeS000G026082F03AtanP3 = N3.frac (422900092476743589531233326417289721206169074369326414839289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanP3_exact : (q11EdgeS000G026082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G026082F03AtanP3 = N3.frac (422900092476743589531233326417289721206169074369326414839289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee9462c0599f95e5
  have hBridge2 : q11EdgeS000G026082F03AtanP2 = N3.frac (5634108247002687201419319655302990996241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd1a429cff354a42
  have hBridge3 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge10 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5634108247002687201419319655302990996241 : Int) * (75060697085776436329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (422900092476743589531233326417289721206169074369326414839289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F03AtanP2 * (q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (422900092476743589531233326417289721206169074369326414839289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (422900092476743589531233326417289721206169074369326414839289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (422900092476743589531233326417289721206169074369326414839289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F03AtanP2 * (q11EdgeS000G026082F03AtanDown ^ 2)) = q11EdgeS000G026082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03AtanDown ^ 2) 2 q11EdgeS000G026082F03AtanP2 q11EdgeS000G026082F03AtanP3 q11EdgeS000G026082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18b540b2fbf9d9d1 : q11EdgeS000G026082F03AtanP4 = N3.frac (31743175738943692976355885171195025704946256877793598807997568377513113676130081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanP4_exact : (q11EdgeS000G026082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G026082F03AtanP4 = N3.frac (31743175738943692976355885171195025704946256877793598807997568377513113676130081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18b540b2fbf9d9d1
  have hBridge2 : q11EdgeS000G026082F03AtanP3 = N3.frac (422900092476743589531233326417289721206169074369326414839289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee9462c0599f95e5
  have hBridge3 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge10 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (422900092476743589531233326417289721206169074369326414839289 : Int) * (75060697085776436329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31743175738943692976355885171195025704946256877793598807997568377513113676130081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F03AtanP3 * (q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (31743175738943692976355885171195025704946256877793598807997568377513113676130081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31743175738943692976355885171195025704946256877793598807997568377513113676130081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31743175738943692976355885171195025704946256877793598807997568377513113676130081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F03AtanP3 * (q11EdgeS000G026082F03AtanDown ^ 2)) = q11EdgeS000G026082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03AtanDown ^ 2) 3 q11EdgeS000G026082F03AtanP3 q11EdgeS000G026082F03AtanP4 q11EdgeS000G026082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1ae651297e760374 : q11EdgeS000G026082F03AtanP5 = N3.frac (2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanP5_exact : (q11EdgeS000G026082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G026082F03AtanP5 = N3.frac (2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ae651297e760374
  have hBridge2 : q11EdgeS000G026082F03AtanP4 = N3.frac (31743175738943692976355885171195025704946256877793598807997568377513113676130081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18b540b2fbf9d9d1
  have hBridge3 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge10 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31743175738943692976355885171195025704946256877793598807997568377513113676130081 : Int) * (75060697085776436329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F03AtanP4 * (q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F03AtanP4 * (q11EdgeS000G026082F03AtanDown ^ 2)) = q11EdgeS000G026082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03AtanDown ^ 2) 4 q11EdgeS000G026082F03AtanP4 q11EdgeS000G026082F03AtanP5 q11EdgeS000G026082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d0e84c663ea8cd7 : q11EdgeS000G026082F03AtanP6 = N3.frac (178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanP6_exact : (q11EdgeS000G026082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G026082F03AtanP6 = N3.frac (178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0d0e84c663ea8cd7
  have hBridge2 : q11EdgeS000G026082F03AtanP5 = N3.frac (2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ae651297e760374
  have hBridge3 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8663757677 : Int) * (8663757677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75060697085776436329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F03AtanDown ^ 2) = (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanDown) := pow_two q11EdgeS000G026082F03AtanDown
  have hBridge10 : (q11EdgeS000G026082F03AtanDown ^ 2) = N3.frac (75060697085776436329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2382664898681420131211038467304378039177627776010072292111607618879267159091133573129568020018112649 : Int) * (75060697085776436329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F03AtanP5 * (q11EdgeS000G026082F03AtanDown ^ 2)) = N3.frac (178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F03AtanP5 * (q11EdgeS000G026082F03AtanDown ^ 2)) = q11EdgeS000G026082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F03AtanDown ^ 2) 5 q11EdgeS000G026082F03AtanP5 q11EdgeS000G026082F03AtanP6 q11EdgeS000G026082F03AtanP5_exact hBridge19
def q11EdgeS000G026082F03AtanSeries : QI := ⟨((1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Rat) / (45045 * 2 ^ 520)), ((1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G026082F03AtanShifted : QI := ⟨((1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Rat) / (45045 * 2 ^ 520)), ((1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G026082F03AtanPositive : QI := ⟨((4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G026082F03AtanValue : QI := ⟨((1718445247801 : Rat) / 1099511627776), ((1718445247803 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b56c05fe5b95abfc : q11EdgeS000G026082F03AtanSeries.lo = N3.frac (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c5a8f369e134831 : q11EdgeS000G026082F03AtanSeries.hi = N3.frac (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanSeries_exact : atser q11EdgeS000G026082F03AtanRatio = q11EdgeS000G026082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082F03AtanRatio q11EdgeS000G026082F03AtanDown q11EdgeS000G026082F03AtanUp q11EdgeS000G026082F03AtanH0 q11EdgeS000G026082F03AtanP6 q11EdgeS000G026082F03AtanSeries
    q11EdgeS000G026082F03AtanDown_exact q11EdgeS000G026082F03AtanUp_exact q11EdgeS000G026082F03AtanH0_exact q11EdgeS000G026082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F03AtanDown = N3.frac (8663757677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082F03AtanUp = N3.frac (4331878839) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082F03AtanH0 = N3.frac (8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f62116ce67a323f
  have hBridge7 : q11EdgeS000G026082F03AtanP6 = N3.frac (178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0d0e84c663ea8cd7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8663757677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8663757677 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8663757677 : Int) * (8947310654848731235895074494177761246253537671893538081409074019823484955514782190424218447355839791533359326354604866150253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (77517331374449592518695649615419470799902174493276347679499716016706967968235197689270698460004177344679221465304256333410811864242281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanH0) = N3.frac (77517331374449592518695649615419470799902174493276347679499716016706967968235197689270698460004177344679221465304256333410811864242281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8663757677 : Int) * (178844488216838279973622071389800793524869778814341561716474709290586551693219130329167179335452144594814590063698025521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1549465307777768688788943578500028684401782436628043663021277059992662461065084589232585686983959275999438959055971687617305674717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanP6) = N3.frac (1549465307777768688788943578500028684401782436628043663021277059992662461065084589232585686983959275999438959055971687617305674717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1549465307777768688788943578500028684401782436628043663021277059992662461065084589232585686983959275999438959055971687617305674717 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1549465307777768688788943578500028684401782436628043663021277059992662461065084589232585686983959275999438959055971687617305674717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanP6) / (13 : Rat)) = N3.frac (1549465307777768688788943578500028684401782436628043663021277059992662461065084589232585686983959275999438959055971687617305674717) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((77517331374449592518695649615419470799902174493276347679499716016706967968235197689270698460004177344679221465304256333410811864242281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1549465307777768688788943578500028684401782436628043663021277059992662461065084589232585686983959275999438959055971687617305674717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanH0) - ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanP6) / (13 : Rat))) = N3.frac (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((77517331374449592518695649615419470799902174493276347679499716016706967968235197689270698460004177344679221465304256333410811864242281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1549465307777768688788943578500028684401782436628043663021277059992662461065084589232585686983959275999438959055971687617305674717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1218265143760538675333785866484766963050121063935867630471157024835491087795763172875669268175044103772226788096659642257738569834524513420320212811301826251333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanH0) + ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanP6) / (13 : Rat))) = N3.frac (1218265143760538675333785866484766963050121063935867630471157024835491087795763172875669268175044103772226788096659642257738569834524513420320212811301826251333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4331878839 : Int) * 1099511627776 - (8663757677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082F03AtanUp - q11EdgeS000G026082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1218265143760538675333785866484766963050121063935867630471157024835491087795763172875669268175044103772226788096659642257738569834524513420320212811301826251333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanH0) + ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F03AtanUp - q11EdgeS000G026082F03AtanDown)) = N3.frac (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082F03AtanSeries.lo = N3.frac (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b56c05fe5b95abfc
  have hBridge52 : q11EdgeS000G026082F03AtanSeries.hi = N3.frac (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c5a8f369e134831
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanH0) - ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanP6) / (13 : Rat))) = q11EdgeS000G026082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanH0) + ((q11EdgeS000G026082F03AtanDown * q11EdgeS000G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F03AtanUp - q11EdgeS000G026082F03AtanDown)) = q11EdgeS000G026082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a2a4d863357d0b67 : q11EdgeS000G026082F03AtanShifted.lo = N3.frac (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_624b9d82c6166363 : q11EdgeS000G026082F03AtanShifted.hi = N3.frac (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanShifted_exact : atanS q11EdgeS000G026082F03AtanReduced = q11EdgeS000G026082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082F03AtanReduced q11EdgeS000G026082F03AtanRatio q11EdgeS000G026082F03AtanIndex q11EdgeS000G026082F03AtanSeries q11EdgeS000G026082F03AtanShifted
    q11EdgeS000G026082F03AtanIndex_exact q11EdgeS000G026082F03AtanRatio_exact q11EdgeS000G026082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F03AtanSeries.lo = N3.frac (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b56c05fe5b95abfc
  have hBridge5 : q11EdgeS000G026082F03AtanSeries.hi = N3.frac (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c5a8f369e134831
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082F03AtanSeries.lo) = N3.frac (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082F03AtanSeries.hi) = N3.frac (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082F03AtanShifted.lo = N3.frac (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2a4d863357d0b67
  have hBridge17 : q11EdgeS000G026082F03AtanShifted.hi = N3.frac (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624b9d82c6166363
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082F03AtanSeries.lo) = q11EdgeS000G026082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082F03AtanSeries.hi) = q11EdgeS000G026082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a6339bc4cfadc943 : q11EdgeS000G026082F03AtanPositive.lo = N3.frac (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbd21897c68aa974 : q11EdgeS000G026082F03AtanPositive.hi = N3.frac (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F03AtanPositive_exact : atanP q11EdgeS000G026082F03AtanMagnitude = q11EdgeS000G026082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082F03AtanMagnitude q11EdgeS000G026082F03AtanReduced q11EdgeS000G026082F03AtanShifted q11EdgeS000G026082F03AtanPositive
    q11EdgeS000G026082F03AtanReduced_exact q11EdgeS000G026082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F03AtanMagnitude = N3.frac (393852282392627738623) (3103414870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt7 : (1 : Int) * 3103414870000000000 < (393852282392627738623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390748867522627738622 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082F03AtanShifted.lo = N3.frac (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2a4d863357d0b67
  have hBridge24 : q11EdgeS000G026082F03AtanShifted.hi = N3.frac (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624b9d82c6166363
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1218265143901157838782769736547351010266154240178313233807500650325941813042088042850805610533363292184721783937554046370102331162849967484793753622923667229253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F03AtanShifted.hi) = N3.frac (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1218265143760538675333785855746972380150184050628488631465958241931138801963420588138219242425893248591190584714840831458900787158412527162436417623373500462523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F03AtanShifted.lo) = N3.frac (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082F03AtanPositive.lo = N3.frac (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6339bc4cfadc943
  have hBridge46 : q11EdgeS000G026082F03AtanPositive.hi = N3.frac (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbd21897c68aa974
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F03AtanShifted.hi) = q11EdgeS000G026082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F03AtanShifted.lo) = q11EdgeS000G026082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082F03AtanValue_exact : atanI q11EdgeS000G026082F03AtanArgument = q11EdgeS000G026082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082F03AtanArgument q11EdgeS000G026082F03AtanMagnitude q11EdgeS000G026082F03AtanPositive q11EdgeS000G026082F03AtanValue
    q11EdgeS000G026082F03AtanMagnitude_exact q11EdgeS000G026082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F03AtanArgument = N3.frac (393852282392627738623) (3103414870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt7 : (0 : Int) * 3103414870000000000 ≤ (393852282392627738623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393852282392627738623 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F03AtanPositive.lo = N3.frac (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6339bc4cfadc943
  have hBridge10 : q11EdgeS000G026082F03AtanPositive.hi = N3.frac (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbd21897c68aa974
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718445247801 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1308078391717682452531276106268395244104998130403089932433485487656929440381163562745967569785920509811448519930610962894453024821189320303070673241436207040112748749737951232 rfl
  have hInt13 : (4609038032125869416230212894111223783749889663368921756550405345142454533340867789421203809578327322054676334591630821549852423994754609093688939942160754575209339750872561807 : Int) * 1099511627776 < ((1718445247801 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1640919206935951758163606491603588832126974688877107136412011705860877496799807743748370456390486545365785293799907905077750801600998830298672997263832631359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G026082F03AtanPositive.lo) = N3.frac (1718445247801) 1099511627776 := root129_rdn_cert (1718445247801 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718445247803 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1308078407929968427735012442542138883718167182243436847600554316077501384518309432452573401713819886201310439800108492601144964534117796320192574447291983545878453218101428223 rfl
  have hInt17 : (4609038032128551513936474450875861481287204450151880321232818383227098679144206821995096752957688256994312239795577912957315160598892231515870312315229912315193346494512187249 : Int) * 1099511627776 ≤ (1718445247803 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1640919190723665782959870155329845192513805637036760221244942877440305552662661874041764624462587168975923373930410375371058861888070354281551096057976854854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G026082F03AtanPositive.hi) = N3.frac (1718445247803) 1099511627776 := root129_rup_cert (1718445247803 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082F03AtanValue.lo = N3.frac (1718445247801) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082F03AtanValue.hi = N3.frac (1718445247803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718445247801 : Int) * 1099511627776 = (1718445247801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082F03AtanPositive.lo) = q11EdgeS000G026082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718445247803 : Int) * 1099511627776 = (1718445247803 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082F03AtanPositive.hi) = q11EdgeS000G026082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082F03 : EV := ⟨⟨((5117803919623 : Rat) / 1099511627776), ((2558901959815 : Rat) / 549755813888)⟩, ⟨((976305161111 : Rat) / 549755813888), ((1952610322223 : Rat) / 1099511627776)⟩, ⟨((1718445247801 : Rat) / 1099511627776), ((1718445247803 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082F03AtU_exact : edge q11EdgeS000G026082F03U q11EdgeS000G026082Y = q11EdgeS000G026082F03 := by
  refine q11Edge082_exact q11EdgeS000G026082F03U q11EdgeS000G026082Y q11EdgeS000G026082F03LogArgument q11EdgeS000G026082F03AtanArgument q11EdgeS000G026082F03LogValue q11EdgeS000G026082F03AtanValue q11EdgeS000G026082F03
    q11EdgeS000G026082F03LogArgument_exact q11EdgeS000G026082F03AtanArgument_exact q11EdgeS000G026082F03LogValue_exact q11EdgeS000G026082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F03U = N3.frac (1181556847177883215869) (200082645882704405000) := rfl
  have hBridge5 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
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
  have hInt17 : 0 < (200082645882704405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200082645882704404999 rfl
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (1181556847177883215869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181556847177883215869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082F03LogValue.lo = N3.frac (976305161111) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G026082F03LogValue.hi = N3.frac (1952610322223) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (976305161111 : Int) * (549755813888 : Int) = (976305161111 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.lo) = N3.frac (976305161111) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952610322223 : Int) * (1099511627776 : Int) = (1952610322223 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.hi) = N3.frac (1952610322223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082F03AtanValue.lo = N3.frac (1718445247801) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082F03AtanValue.hi = N3.frac (1718445247803) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((976305161111 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426549347223 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.lo) - (1 : Rat)) = N3.frac (426549347223) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1181556847177883215869 : Int) * (426549347223 : Int) * (109996597832110652353297776640000 : Int) = (503992301870592055491849944681787 : Int) * 200082645882704405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.lo) - (1 : Rat))) = N3.frac (503992301870592055491849944681787) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1718445247801 : Int) * (343739368225345788604055552 : Int) = (24998665009249022816578125 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082F03AtanValue.lo) = N3.frac (24998665009249022816578125) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((503992301870592055491849944681787 : Int) * 343739368225345788604055552 + (24998665009249022816578125 : Int) * 109996597832110652353297776640000) * (109996597832110652353297776640000 : Int) = (511991874673551742793154944681787 : Int) * 109996597832110652353297776640000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F03AtanValue.lo)) = N3.frac (511991874673551742793154944681787) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952610322223 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853098694447 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.hi) - (1 : Rat)) = N3.frac (853098694447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1181556847177883215869 : Int) * (853098694447 : Int) * (219993195664221304706595553280000 : Int) = (1007984603742365667830877772579443 : Int) * 200082645882704405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.hi) - (1 : Rat))) = N3.frac (1007984603742365667830877772579443) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1718445247803 : Int) * (343739368225345788604055552 : Int) = (24998665009278117330984375 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082F03AtanValue.hi) = N3.frac (24998665009278117330984375) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1007984603742365667830877772579443 : Int) * 343739368225345788604055552 + (24998665009278117330984375 : Int) * 219993195664221304706595553280000) * (219993195664221304706595553280000 : Int) = (1023983749348303662922707772579443 : Int) * 219993195664221304706595553280000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F03AtanValue.hi)) = N3.frac (1023983749348303662922707772579443) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109996597832110652353297776640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5117803919623 : Int) * 109996597832110652353297776640000 ≤ (511991874673551742793154944681787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31984229104599819371691703795712 rfl
  have hInt80 : (511991874673551742793154944681787 : Int) * 1099511627776 < ((5117803919623 : Int)+1) * 109996597832110652353297776640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78012368727510832981606072844287 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F03AtanValue.lo))) = N3.frac (5117803919623) 1099511627776 := root129_rdn_cert (5117803919623 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219993195664221304706595553280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5117803919630 : Int)-1) * 219993195664221304706595553280000 < (1023983749348303662922707772579443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63618220986572317584683872288767 rfl
  have hInt84 : (1023983749348303662922707772579443 : Int) * 1099511627776 ≤ (5117803919630 : Int) * 219993195664221304706595553280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156374974677648987121911680991232 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F03AtanValue.hi))) = N3.frac (5117803919630) 1099511627776 := root129_rup_cert (5117803919630 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082F03.g.lo = N3.frac (5117803919623) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5117803919623 : Int) * 1099511627776 = (5117803919623 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F03AtanValue.lo))) = q11EdgeS000G026082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082F03.g.hi = N3.frac (2558901959815) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5117803919630 : Int) * 549755813888 = (2558901959815 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F03AtanValue.hi))) = q11EdgeS000G026082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082F03.l.lo = N3.frac (976305161111) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976305161111 : Int) * 549755813888 = (976305161111 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.lo) = q11EdgeS000G026082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082F03.l.hi = N3.frac (1952610322223) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952610322223 : Int) * 1099511627776 = (1952610322223 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F03LogValue.hi) = q11EdgeS000G026082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082F03.a.lo = N3.frac (1718445247801) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718445247801 : Int) * 1099511627776 = (1718445247801 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082F03AtanValue.lo = q11EdgeS000G026082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082F03.a.hi = N3.frac (1718445247803) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718445247803 : Int) * 1099511627776 = (1718445247803 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082F03AtanValue.hi = q11EdgeS000G026082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082F03_exact : edge (q11EdgeS000G026082X + frequencyEdge 3) q11EdgeS000G026082Y = q11EdgeS000G026082F03 := by
  rw [q11EdgeS000G026082F03U_exact]
  exact q11EdgeS000G026082F03AtU_exact

end Li2Lean.P0.Q11Data
end
