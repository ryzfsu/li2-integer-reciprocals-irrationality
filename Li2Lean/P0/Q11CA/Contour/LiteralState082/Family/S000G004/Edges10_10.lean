/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G004.Coordinates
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
def q11EdgeS000G004082F01U : Rat := ((195320803984421909141 : Rat) / 50000595632258045000)
def q11EdgeS000G004082F01LogArgument : Rat := ((38150372646877186226737815642811259357881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082F01AtanArgument : Rat := ((195320803984421909141 : Rat) / 395193315000000000)
theorem q11EdgeS000G004082F01U_exact : q11EdgeS000G004082X + frequencyEdge 1 = q11EdgeS000G004082F01U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 2 + (3 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (195320803984421909141 : Int) * 50000595632258045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G004082X + frequencyEdge 1) = N3.frac (195320803984421909141) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082F01U = N3.frac (195320803984421909141) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (195320803984421909141 : Int) * 50000595632258045000 = (195320803984421909141 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X + frequencyEdge 1) = q11EdgeS000G004082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082F01LogArgument_exact : q11EdgeS000G004082F01U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082F01LogArgument := by
  have hBridge1 : q11EdgeS000G004082F01U = N3.frac (195320803984421909141) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (195320803984421909141 : Int) * (195320803984421909141 : Int) * (2500059563580582286823785467222025000000 : Int) = (38150216469120965537512815642811259357881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082F01U * q11EdgeS000G004082F01U) = N3.frac (38150216469120965537512815642811259357881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01U ^ 2) = (q11EdgeS000G004082F01U * q11EdgeS000G004082F01U) := pow_two q11EdgeS000G004082F01U
  have hBridge8 : (q11EdgeS000G004082F01U ^ 2) = N3.frac (38150216469120965537512815642811259357881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt10 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79038663000000 : Int) * (79038663000000 : Int) * (100002382543223291472951418688881 : Int) = (6247110248827569000000000000 : Int) * 10000119126451609 * 10000119126451609 := rfl
  have hBridge14 : (q11EdgeS000G004082Y * q11EdgeS000G004082Y) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G004082Y ^ 2) = (q11EdgeS000G004082Y * q11EdgeS000G004082Y) := pow_two q11EdgeS000G004082Y
  have hBridge16 : (q11EdgeS000G004082Y ^ 2) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := hBridge15.trans hBridge14
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((38150216469120965537512815642811259357881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (38150372646877186226737815642811259357881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082F01U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (38150372646877186226737815642811259357881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082F01LogArgument = N3.frac (38150372646877186226737815642811259357881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38150372646877186226737815642811259357881 : Int) * 2500059563580582286823785467222025000000 = (38150372646877186226737815642811259357881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082F01U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082F01AtanArgument_exact : q11EdgeS000G004082F01U / q11EdgeS000G004082Y = q11EdgeS000G004082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G004082F01U = N3.frac (195320803984421909141) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (195320803984421909141 : Int) * 10000119126451609 * (395193315000000000 : Int) = (195320803984421909141 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082F01U / q11EdgeS000G004082Y) = N3.frac (195320803984421909141) (395193315000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082F01AtanArgument = N3.frac (195320803984421909141) (395193315000000000) := rfl
  have hInt10 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195320803984421909141 : Int) * 395193315000000000 = (195320803984421909141 : Int) * 395193315000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082F01U / q11EdgeS000G004082Y) = q11EdgeS000G004082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082F01LogK : Int := 4
def q11EdgeS000G004082F01LogDown : Rat := ((524322236911 : Rat) / 549755813888)
def q11EdgeS000G004082F01LogUp : Rat := ((1048644473823 : Rat) / 1099511627776)
def q11EdgeS000G004082F01LogY : Rat := ((-25433576977 : Rat) / 1074078050799)
theorem q11EdgeS000G004082F01LogK_exact : logRed q11EdgeS000G004082F01LogArgument = q11EdgeS000G004082F01LogK := by
  have hBridge1 : q11EdgeS000G004082F01LogArgument = N3.frac (38150372646877186226737815642811259357881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-742933980905005656694384018535081575479 : Int) * 38150372646877186226737815642811259357881 + (11337013180182314139190137604130598342295 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082F01LogArgument.num = (38150372646877186226737815642811259357881 : Int) ∧ q11EdgeS000G004082F01LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-742933980905005656694384018535081575479) (11337013180182314139190137604130598342295) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 38150372646877186226737815642811259357881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38150372646877186226737815642811259357881 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38150372646877186226737815642811259357881 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40000953017289316589180567475552400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38150372646877186226737815642811259357881 : Int) * 1 * (40000953017289316589180567475552400000000 : Int) = (38150372646877186226737815642811259357881 : Int) * 2500059563580582286823785467222025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082F01LogArgument / pow2z (4 : Int)) = N3.frac (38150372646877186226737815642811259357881) (40000953017289316589180567475552400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40000953017289316589180567475552400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000953017289316589180567475552399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (38150372646877186226737815642811259357881 : Int) * 3 ≤ (4 : Int) * 40000953017289316589180567475552400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45552694128525707676508822973775821926357 rfl
  have hBridge42 : (q11EdgeS000G004082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40000953017289316589180567475552400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000953017289316589180567475552399999999 rfl
  have hInt45 : (2 : Int) * 40000953017289316589180567475552400000000 ≤ (38150372646877186226737815642811259357881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34449211906052925501852311977328978073643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 130 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G004082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38150372646877186226737815642811259357881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G004082F01LogDown_exact : rdn (q11EdgeS000G004082F01LogArgument / pow2z q11EdgeS000G004082F01LogK) = q11EdgeS000G004082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogArgument = N3.frac (38150372646877186226737815642811259357881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40000953017289316589180567475552400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38150372646877186226737815642811259357881 : Int) * 1 * (40000953017289316589180567475552400000000 : Int) = (38150372646877186226737815642811259357881 : Int) * 2500059563580582286823785467222025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F01LogArgument / pow2z q11EdgeS000G004082F01LogK) = N3.frac (38150372646877186226737815642811259357881) (40000953017289316589180567475552400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40000953017289316589180567475552400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048644473822 : Int) * 40000953017289316589180567475552400000000 ≤ (38150372646877186226737815642811259357881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35022007915951173253990222534978044102656 rfl
  have hInt18 : (38150372646877186226737815642811259357881 : Int) * 1099511627776 < ((1048644473822 : Int)+1) * 40000953017289316589180567475552400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4978945101338143335190344940574355897343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082F01LogArgument / pow2z q11EdgeS000G004082F01LogK)) = N3.frac (1048644473822) 1099511627776 := root129_rdn_cert (1048644473822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F01LogDown = N3.frac (524322236911) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048644473822 : Int) * 549755813888 = (524322236911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082F01LogArgument / pow2z q11EdgeS000G004082F01LogK)) = q11EdgeS000G004082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F01LogUp_exact : rup (q11EdgeS000G004082F01LogArgument / pow2z q11EdgeS000G004082F01LogK) = q11EdgeS000G004082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogArgument = N3.frac (38150372646877186226737815642811259357881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40000953017289316589180567475552400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38150372646877186226737815642811259357881 : Int) * 1 * (40000953017289316589180567475552400000000 : Int) = (38150372646877186226737815642811259357881 : Int) * 2500059563580582286823785467222025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F01LogArgument / pow2z q11EdgeS000G004082F01LogK) = N3.frac (38150372646877186226737815642811259357881) (40000953017289316589180567475552400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40000953017289316589180567475552400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048644473823 : Int)-1) * 40000953017289316589180567475552400000000 < (38150372646877186226737815642811259357881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35022007915951173253990222534978044102655 rfl
  have hInt18 : (38150372646877186226737815642811259357881 : Int) * 1099511627776 ≤ (1048644473823 : Int) * 40000953017289316589180567475552400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4978945101338143335190344940574355897344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082F01LogArgument / pow2z q11EdgeS000G004082F01LogK)) = N3.frac (1048644473823) 1099511627776 := root129_rup_cert (1048644473823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F01LogUp = N3.frac (1048644473823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048644473823 : Int) * 1099511627776 = (1048644473823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082F01LogArgument / pow2z q11EdgeS000G004082F01LogK)) = q11EdgeS000G004082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F01LogY_exact : logCoordinate q11EdgeS000G004082F01LogDown = q11EdgeS000G004082F01LogY := by
  have hBridge1 : q11EdgeS000G004082F01LogDown = N3.frac (524322236911) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524322236911 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25433576977 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082F01LogDown - (1 : Rat)) = N3.frac (-25433576977) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524322236911 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1074078050799 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082F01LogDown + (1 : Rat)) = N3.frac (1074078050799) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25433576977 : Int) * 549755813888 * (1074078050799 : Int) = (-25433576977 : Int) * 549755813888 * (1074078050799 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082F01LogDown - (1 : Rat)) / (q11EdgeS000G004082F01LogDown + (1 : Rat))) = N3.frac (-25433576977) (1074078050799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082F01LogDown = ((q11EdgeS000G004082F01LogDown - (1 : Rat)) / (q11EdgeS000G004082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082F01LogDown = N3.frac (-25433576977) (1074078050799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt23 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25433576977 : Int) * 1074078050799 = (-25433576977 : Int) * 1074078050799 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082F01LogDown = q11EdgeS000G004082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082F01LogH0 : Rat := ((29143155532277376887435327512414619451425632884416162011769432410195962050011390133893831080481675066012278444601209089636 : Rat) / 29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755)
def q11EdgeS000G004082F01LogH1 : Rat := ((8421871055092403066188489161541595077825647950401572573473161823019206736423542180544416105806289 : Rat) / 25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755)
def q11EdgeS000G004082F01LogH2 : Rat := ((4380422411272593728717244577064808443200024395095563160558151117182156576 : Rat) / 21893339692632640825419050241571539599731850248565377569152755148166616755)
def q11EdgeS000G004082F01LogH3 : Rat := ((542452524513555753644439407992723391346754706005 : Rat) / 3795511641377973798454579733472239057072863704951)
def q11EdgeS000G004082F01LogH4 : Rat := ((156739531516426868272212 : Rat) / 1410008916809996829991379)
def q11EdgeS000G004082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F01LogP1 : Rat := ((646866837844984458529 : Rat) / 1153643659208179224538401)
def q11EdgeS000G004082F01LogP2 : Rat := ((418436705903569417719622540701547320843841 : Rat) / 1330893692431237565691865620827927981051523636801)
def q11EdgeS000G004082F01LogP3 : Rat := ((270672828786113689616810007857692746933039825296620622749569889 : Rat) / 1535377069353457928016400926032289790111064822626662842512011400001295201)
def q11EdgeS000G004082F01LogP4 : Rat := ((175089276847430245595172632187945427312317663639122851225242250935451184824307633281 : Rat) / 1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601)
def q11EdgeS000G004082F01LogP5 : Rat := ((113259446854862252337442525271715082039743081675969577008640603524447546718747642594515489702267284703649 : Rat) / 2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001)
def q11EdgeS000G004082F01LogP6 : Rat := ((73263780243076815614167135334042137493622682732882219916050243731353784641835095444324115801933597956001507977156934495472321 : Rat) / 2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401)
theorem q11EdgeS000G004082F01LogH6_exact : hsum (q11EdgeS000G004082F01LogY ^ 2) 6 0 = q11EdgeS000G004082F01LogH6 := by
  have hBridge1 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt2 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge6 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge8 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082F01LogH5_exact : hsum (q11EdgeS000G004082F01LogY ^ 2) 5 1 = q11EdgeS000G004082F01LogH5 := by
  have hBridge1 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt2 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge6 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge8 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646866837844984458529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153643659208179224538401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH6)) = q11EdgeS000G004082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 5 0 q11EdgeS000G004082F01LogH6 q11EdgeS000G004082F01LogH5 q11EdgeS000G004082F01LogH6_exact hBridge32
theorem q11EdgeS000G004082F01LogH4_exact : hsum (q11EdgeS000G004082F01LogY ^ 2) 4 2 = q11EdgeS000G004082F01LogH4 := by
  have hBridge1 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt2 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge6 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge8 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogH4 = N3.frac (156739531516426868272212) (1410008916809996829991379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12690080251289971469922411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646866837844984458529 : Int) * (1 : Int) * (12690080251289971469922411 : Int) = (646866837844984458529 : Int) * 1153643659208179224538401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH5) = N3.frac (646866837844984458529) (12690080251289971469922411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12690080251289971469922411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1410008916809996829991379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12690080251289971469922411 + (646866837844984458529 : Int) * 9) * (1410008916809996829991379 : Int) = (156739531516426868272212 : Int) * 9 * 12690080251289971469922411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH5)) = N3.frac (156739531516426868272212) (1410008916809996829991379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1410008916809996829991379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1410008916809996829991379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156739531516426868272212 : Int) * 1410008916809996829991379 = (156739531516426868272212 : Int) * 1410008916809996829991379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH5)) = q11EdgeS000G004082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 4 1 q11EdgeS000G004082F01LogH5 q11EdgeS000G004082F01LogH4 q11EdgeS000G004082F01LogH5_exact hBridge32
theorem q11EdgeS000G004082F01LogH3_exact : hsum (q11EdgeS000G004082F01LogY ^ 2) 3 3 = q11EdgeS000G004082F01LogH3 := by
  have hBridge1 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt2 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge6 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge8 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogH3 = N3.frac (542452524513555753644439407992723391346754706005) (3795511641377973798454579733472239057072863704951) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F01LogH4 = N3.frac (156739531516426868272212) (1410008916809996829991379) := rfl
  have hInt19 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1410008916809996829991379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (542215948768281971207797104781748436724694814993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646866837844984458529 : Int) * (156739531516426868272212 : Int) * (542215948768281971207797104781748436724694814993 : Int) = (33796535039111776663186172996422088865698716 : Int) * 1153643659208179224538401 * 1410008916809996829991379 := rfl
  have hBridge23 : ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH4) = N3.frac (33796535039111776663186172996422088865698716) (542215948768281971207797104781748436724694814993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542215948768281971207797104781748436724694814993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3795511641377973798454579733472239057072863704951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 542215948768281971207797104781748436724694814993 + (33796535039111776663186172996422088865698716 : Int) * 7) * (3795511641377973798454579733472239057072863704951 : Int) = (542452524513555753644439407992723391346754706005 : Int) * 7 * 542215948768281971207797104781748436724694814993 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH4)) = N3.frac (542452524513555753644439407992723391346754706005) (3795511641377973798454579733472239057072863704951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3795511641377973798454579733472239057072863704951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3795511641377973798454579733472239057072863704951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (542452524513555753644439407992723391346754706005 : Int) * 3795511641377973798454579733472239057072863704951 = (542452524513555753644439407992723391346754706005 : Int) * 3795511641377973798454579733472239057072863704951 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH4)) = q11EdgeS000G004082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 3 2 q11EdgeS000G004082F01LogH4 q11EdgeS000G004082F01LogH3 q11EdgeS000G004082F01LogH4_exact hBridge32
theorem q11EdgeS000G004082F01LogH2_exact : hsum (q11EdgeS000G004082F01LogY ^ 2) 2 4 = q11EdgeS000G004082F01LogH2 := by
  have hBridge1 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt2 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge6 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge8 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogH2 = N3.frac (4380422411272593728717244577064808443200024395095563160558151117182156576) (21893339692632640825419050241571539599731850248565377569152755148166616755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F01LogH3 = N3.frac (542452524513555753644439407992723391346754706005) (3795511641377973798454579733472239057072863704951) := rfl
  have hInt19 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3795511641377973798454579733472239057072863704951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4378667938526528165083810048314307919946370049713075513830551029633323351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646866837844984458529 : Int) * (542452524513555753644439407992723391346754706005 : Int) * (4378667938526528165083810048314307919946370049713075513830551029633323351 : Int) = (350894549213112726686905750100104650730869076497529345520017509766645 : Int) * 1153643659208179224538401 * 3795511641377973798454579733472239057072863704951 := rfl
  have hBridge23 : ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH3) = N3.frac (350894549213112726686905750100104650730869076497529345520017509766645) (4378667938526528165083810048314307919946370049713075513830551029633323351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4378667938526528165083810048314307919946370049713075513830551029633323351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21893339692632640825419050241571539599731850248565377569152755148166616755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4378667938526528165083810048314307919946370049713075513830551029633323351 + (350894549213112726686905750100104650730869076497529345520017509766645 : Int) * 5) * (21893339692632640825419050241571539599731850248565377569152755148166616755 : Int) = (4380422411272593728717244577064808443200024395095563160558151117182156576 : Int) * 5 * 4378667938526528165083810048314307919946370049713075513830551029633323351 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH3)) = N3.frac (4380422411272593728717244577064808443200024395095563160558151117182156576) (21893339692632640825419050241571539599731850248565377569152755148166616755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21893339692632640825419050241571539599731850248565377569152755148166616755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21893339692632640825419050241571539599731850248565377569152755148166616755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4380422411272593728717244577064808443200024395095563160558151117182156576 : Int) * 21893339692632640825419050241571539599731850248565377569152755148166616755 = (4380422411272593728717244577064808443200024395095563160558151117182156576 : Int) * 21893339692632640825419050241571539599731850248565377569152755148166616755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH3)) = q11EdgeS000G004082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 2 3 q11EdgeS000G004082F01LogH3 q11EdgeS000G004082F01LogH2 q11EdgeS000G004082F01LogH3_exact hBridge32
theorem q11EdgeS000G004082F01LogH1_exact : hsum (q11EdgeS000G004082F01LogY ^ 2) 1 5 = q11EdgeS000G004082F01LogH1 := by
  have hBridge1 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt2 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge6 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge8 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogH1 = N3.frac (8421871055092403066188489161541595077825647950401572573473161823019206736423542180544416105806289) (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F01LogH2 = N3.frac (4380422411272593728717244577064808443200024395095563160558151117182156576) (21893339692632640825419050241571539599731850248565377569152755148166616755) := rfl
  have hInt19 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21893339692632640825419050241571539599731850248565377569152755148166616755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646866837844984458529 : Int) * (4380422411272593728717244577064808443200024395095563160558151117182156576 : Int) * (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 : Int) = (2833549993605204709398829224598857408359662713296785319933389568174187188325391114631856636704 : Int) * 1153643659208179224538401 * 21893339692632640825419050241571539599731850248565377569152755148166616755 := rfl
  have hBridge23 : ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH2) = N3.frac (2833549993605204709398829224598857408359662713296785319933389568174187188325391114631856636704) (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 + (2833549993605204709398829224598857408359662713296785319933389568174187188325391114631856636704 : Int) * 3) * (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 : Int) = (8421871055092403066188489161541595077825647950401572573473161823019206736423542180544416105806289 : Int) * 3 * 25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH2)) = N3.frac (8421871055092403066188489161541595077825647950401572573473161823019206736423542180544416105806289) (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8421871055092403066188489161541595077825647950401572573473161823019206736423542180544416105806289 : Int) * 25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 = (8421871055092403066188489161541595077825647950401572573473161823019206736423542180544416105806289 : Int) * 25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH2)) = q11EdgeS000G004082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 1 4 q11EdgeS000G004082F01LogH2 q11EdgeS000G004082F01LogH1 q11EdgeS000G004082F01LogH2_exact hBridge32
theorem q11EdgeS000G004082F01LogH0_exact : hsum (q11EdgeS000G004082F01LogY ^ 2) 0 6 = q11EdgeS000G004082F01LogH0 := by
  have hBridge1 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt2 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge6 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge8 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F01LogH0 = N3.frac (29143155532277376887435327512414619451425632884416162011769432410195962050011390133893831080481675066012278444601209089636) (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F01LogH1 = N3.frac (8421871055092403066188489161541595077825647950401572573473161823019206736423542180544416105806289) (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755) := rfl
  have hInt19 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646866837844984458529 : Int) * (8421871055092403066188489161541595077825647950401572573473161823019206736423542180544416105806289 : Int) * (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 : Int) = (5447829098145825667442761762679893513945655654899274878467185741951904763776868354808805395810286901737086883627888881 : Int) * 1153643659208179224538401 * 25257112515296393584437270996950988661251864863064827364459685300353097647705650368289352747508755 := rfl
  have hBridge23 : ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH1) = N3.frac (5447829098145825667442761762679893513945655654899274878467185741951904763776868354808805395810286901737086883627888881) (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 + (5447829098145825667442761762679893513945655654899274878467185741951904763776868354808805395810286901737086883627888881 : Int) * 1) * (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 : Int) = (29143155532277376887435327512414619451425632884416162011769432410195962050011390133893831080481675066012278444601209089636 : Int) * 1 * 29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH1)) = N3.frac (29143155532277376887435327512414619451425632884416162011769432410195962050011390133893831080481675066012278444601209089636) (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29143155532277376887435327512414619451425632884416162011769432410195962050011390133893831080481675066012278444601209089636 : Int) * 29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 = (29143155532277376887435327512414619451425632884416162011769432410195962050011390133893831080481675066012278444601209089636 : Int) * 29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F01LogY ^ 2) * q11EdgeS000G004082F01LogH1)) = q11EdgeS000G004082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 0 5 q11EdgeS000G004082F01LogH1 q11EdgeS000G004082F01LogH0 q11EdgeS000G004082F01LogH1_exact hBridge32
theorem q11EdgeS000G004082F01LogP0_exact : (q11EdgeS000G004082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F01LogP0 := by
  have hBridge1 : q11EdgeS000G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082F01LogP1_exact : (q11EdgeS000G004082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F01LogP1 := by
  have hBridge1 : q11EdgeS000G004082F01LogP1 = N3.frac (646866837844984458529) (1153643659208179224538401) := rfl
  have hBridge2 : q11EdgeS000G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt4 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge8 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge10 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (646866837844984458529 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1 * 1153643659208179224538401 := rfl
  have hBridge15 : (q11EdgeS000G004082F01LogP0 * (q11EdgeS000G004082F01LogY ^ 2)) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (646866837844984458529 : Int) * 1153643659208179224538401 = (646866837844984458529 : Int) * 1153643659208179224538401 := rfl
  have hBridge19 : (q11EdgeS000G004082F01LogP0 * (q11EdgeS000G004082F01LogY ^ 2)) = q11EdgeS000G004082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 0 q11EdgeS000G004082F01LogP0 q11EdgeS000G004082F01LogP1 q11EdgeS000G004082F01LogP0_exact hBridge19
theorem q11EdgeS000G004082F01LogP2_exact : (q11EdgeS000G004082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F01LogP2 := by
  have hBridge1 : q11EdgeS000G004082F01LogP2 = N3.frac (418436705903569417719622540701547320843841) (1330893692431237565691865620827927981051523636801) := rfl
  have hBridge2 : q11EdgeS000G004082F01LogP1 = N3.frac (646866837844984458529) (1153643659208179224538401) := rfl
  have hBridge3 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt4 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge8 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge10 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge9.trans hBridge8
  have hInt11 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330893692431237565691865620827927981051523636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646866837844984458529 : Int) * (646866837844984458529 : Int) * (1330893692431237565691865620827927981051523636801 : Int) = (418436705903569417719622540701547320843841 : Int) * 1153643659208179224538401 * 1153643659208179224538401 := rfl
  have hBridge15 : (q11EdgeS000G004082F01LogP1 * (q11EdgeS000G004082F01LogY ^ 2)) = N3.frac (418436705903569417719622540701547320843841) (1330893692431237565691865620827927981051523636801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330893692431237565691865620827927981051523636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330893692431237565691865620827927981051523636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418436705903569417719622540701547320843841 : Int) * 1330893692431237565691865620827927981051523636801 = (418436705903569417719622540701547320843841 : Int) * 1330893692431237565691865620827927981051523636801 := rfl
  have hBridge19 : (q11EdgeS000G004082F01LogP1 * (q11EdgeS000G004082F01LogY ^ 2)) = q11EdgeS000G004082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 1 q11EdgeS000G004082F01LogP1 q11EdgeS000G004082F01LogP2 q11EdgeS000G004082F01LogP1_exact hBridge19
theorem q11EdgeS000G004082F01LogP3_exact : (q11EdgeS000G004082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F01LogP3 := by
  have hBridge1 : q11EdgeS000G004082F01LogP3 = N3.frac (270672828786113689616810007857692746933039825296620622749569889) (1535377069353457928016400926032289790111064822626662842512011400001295201) := rfl
  have hBridge2 : q11EdgeS000G004082F01LogP2 = N3.frac (418436705903569417719622540701547320843841) (1330893692431237565691865620827927981051523636801) := rfl
  have hBridge3 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt4 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge8 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge10 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge9.trans hBridge8
  have hInt11 : (1330893692431237565691865620827927981051523636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1535377069353457928016400926032289790111064822626662842512011400001295201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (418436705903569417719622540701547320843841 : Int) * (646866837844984458529 : Int) * (1535377069353457928016400926032289790111064822626662842512011400001295201 : Int) = (270672828786113689616810007857692746933039825296620622749569889 : Int) * 1330893692431237565691865620827927981051523636801 * 1153643659208179224538401 := rfl
  have hBridge15 : (q11EdgeS000G004082F01LogP2 * (q11EdgeS000G004082F01LogY ^ 2)) = N3.frac (270672828786113689616810007857692746933039825296620622749569889) (1535377069353457928016400926032289790111064822626662842512011400001295201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1535377069353457928016400926032289790111064822626662842512011400001295201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1535377069353457928016400926032289790111064822626662842512011400001295201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270672828786113689616810007857692746933039825296620622749569889 : Int) * 1535377069353457928016400926032289790111064822626662842512011400001295201 = (270672828786113689616810007857692746933039825296620622749569889 : Int) * 1535377069353457928016400926032289790111064822626662842512011400001295201 := rfl
  have hBridge19 : (q11EdgeS000G004082F01LogP2 * (q11EdgeS000G004082F01LogY ^ 2)) = q11EdgeS000G004082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 2 q11EdgeS000G004082F01LogP2 q11EdgeS000G004082F01LogP3 q11EdgeS000G004082F01LogP2_exact hBridge19
theorem q11EdgeS000G004082F01LogP4_exact : (q11EdgeS000G004082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F01LogP4 := by
  have hBridge1 : q11EdgeS000G004082F01LogP4 = N3.frac (175089276847430245595172632187945427312317663639122851225242250935451184824307633281) (1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601) := rfl
  have hBridge2 : q11EdgeS000G004082F01LogP3 = N3.frac (270672828786113689616810007857692746933039825296620622749569889) (1535377069353457928016400926032289790111064822626662842512011400001295201) := rfl
  have hBridge3 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt4 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge8 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge10 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge9.trans hBridge8
  have hInt11 : (1535377069353457928016400926032289790111064822626662842512011400001295201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (270672828786113689616810007857692746933039825296620622749569889 : Int) * (646866837844984458529 : Int) * (1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601 : Int) = (175089276847430245595172632187945427312317663639122851225242250935451184824307633281 : Int) * 1535377069353457928016400926032289790111064822626662842512011400001295201 * 1153643659208179224538401 := rfl
  have hBridge15 : (q11EdgeS000G004082F01LogP3 * (q11EdgeS000G004082F01LogY ^ 2)) = N3.frac (175089276847430245595172632187945427312317663639122851225242250935451184824307633281) (1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175089276847430245595172632187945427312317663639122851225242250935451184824307633281 : Int) * 1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601 = (175089276847430245595172632187945427312317663639122851225242250935451184824307633281 : Int) * 1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601 := rfl
  have hBridge19 : (q11EdgeS000G004082F01LogP3 * (q11EdgeS000G004082F01LogY ^ 2)) = q11EdgeS000G004082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 3 q11EdgeS000G004082F01LogP3 q11EdgeS000G004082F01LogP4 q11EdgeS000G004082F01LogP3_exact hBridge19
theorem q11EdgeS000G004082F01LogP5_exact : (q11EdgeS000G004082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F01LogP5 := by
  have hBridge1 : q11EdgeS000G004082F01LogP5 = N3.frac (113259446854862252337442525271715082039743081675969577008640603524447546718747642594515489702267284703649) (2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001) := rfl
  have hBridge2 : q11EdgeS000G004082F01LogP4 = N3.frac (175089276847430245595172632187945427312317663639122851225242250935451184824307633281) (1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601) := rfl
  have hBridge3 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt4 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge8 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge10 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge9.trans hBridge8
  have hInt11 : (1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175089276847430245595172632187945427312317663639122851225242250935451184824307633281 : Int) * (646866837844984458529 : Int) * (2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001 : Int) = (113259446854862252337442525271715082039743081675969577008640603524447546718747642594515489702267284703649 : Int) * 1771278020553253576051444979006952451568312600786364516468601306778009445423513142711201361513601 * 1153643659208179224538401 := rfl
  have hBridge15 : (q11EdgeS000G004082F01LogP4 * (q11EdgeS000G004082F01LogY ^ 2)) = N3.frac (113259446854862252337442525271715082039743081675969577008640603524447546718747642594515489702267284703649) (2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113259446854862252337442525271715082039743081675969577008640603524447546718747642594515489702267284703649 : Int) * 2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001 = (113259446854862252337442525271715082039743081675969577008640603524447546718747642594515489702267284703649 : Int) * 2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001 := rfl
  have hBridge19 : (q11EdgeS000G004082F01LogP4 * (q11EdgeS000G004082F01LogY ^ 2)) = q11EdgeS000G004082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 4 q11EdgeS000G004082F01LogP4 q11EdgeS000G004082F01LogP5 q11EdgeS000G004082F01LogP4_exact hBridge19
theorem q11EdgeS000G004082F01LogP6_exact : (q11EdgeS000G004082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F01LogP6 := by
  have hBridge1 : q11EdgeS000G004082F01LogP6 = N3.frac (73263780243076815614167135334042137493622682732882219916050243731353784641835095444324115801933597956001507977156934495472321) (2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401) := rfl
  have hBridge2 : q11EdgeS000G004082F01LogP5 = N3.frac (113259446854862252337442525271715082039743081675969577008640603524447546718747642594515489702267284703649) (2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001) := rfl
  have hBridge3 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hInt4 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge8 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge10 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge9.trans hBridge8
  have hInt11 : (2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113259446854862252337442525271715082039743081675969577008640603524447546718747642594515489702267284703649 : Int) * (646866837844984458529 : Int) * (2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401 : Int) = (73263780243076815614167135334042137493622682732882219916050243731353784641835095444324115801933597956001507977156934495472321 : Int) * 2043423657106075944591513995500265891074326117341698945184561197559112399796585865375463899811216491002557445865908292001 * 1153643659208179224538401 := rfl
  have hBridge15 : (q11EdgeS000G004082F01LogP5 * (q11EdgeS000G004082F01LogY ^ 2)) = N3.frac (73263780243076815614167135334042137493622682732882219916050243731353784641835095444324115801933597956001507977156934495472321) (2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73263780243076815614167135334042137493622682732882219916050243731353784641835095444324115801933597956001507977156934495472321 : Int) * 2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401 = (73263780243076815614167135334042137493622682732882219916050243731353784641835095444324115801933597956001507977156934495472321 : Int) * 2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401 := rfl
  have hBridge19 : (q11EdgeS000G004082F01LogP5 * (q11EdgeS000G004082F01LogY ^ 2)) = q11EdgeS000G004082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01LogY ^ 2) 5 q11EdgeS000G004082F01LogP5 q11EdgeS000G004082F01LogP6 q11EdgeS000G004082F01LogP5_exact hBridge19
def q11EdgeS000G004082F01LogPositive : QI := ⟨((23409469869 : Rat) / 8589934592), ((2996412143235 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F01LogPositive_exact : logPos q11EdgeS000G004082F01LogArgument q11EdgeS000G004082F01LogK = q11EdgeS000G004082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082F01LogArgument q11EdgeS000G004082F01LogK q11EdgeS000G004082F01LogDown q11EdgeS000G004082F01LogUp q11EdgeS000G004082F01LogY q11EdgeS000G004082F01LogH0 q11EdgeS000G004082F01LogP6 q11EdgeS000G004082F01LogPositive
    q11EdgeS000G004082F01LogDown_exact q11EdgeS000G004082F01LogUp_exact q11EdgeS000G004082F01LogY_exact q11EdgeS000G004082F01LogH0_exact q11EdgeS000G004082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F01LogDown = N3.frac (524322236911) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G004082F01LogUp = N3.frac (1048644473823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082F01LogY = N3.frac (-25433576977) (1074078050799) := rfl
  have hBridge7 : q11EdgeS000G004082F01LogH0 = N3.frac (29143155532277376887435327512414619451425632884416162011769432410195962050011390133893831080481675066012278444601209089636) (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755) := rfl
  have hBridge8 : q11EdgeS000G004082F01LogP6 = N3.frac (73263780243076815614167135334042137493622682732882219916050243731353784641835095444324115801933597956001507977156934495472321) (2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524322236911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524322236910 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1074078050799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074078050798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25433576977 : Int) * 1 < (0 : Int) * 1074078050799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25433576976 rfl
  have hBridge16 : q11EdgeS000G004082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082F01LogY) = N3.frac (25433576977) (1074078050799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25433576977) (1074078050799))
  have hInt18 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25433576977 : Int) * (29143155532277376887435327512414619451425632884416162011769432410195962050011390133893831080481675066012278444601209089636 : Int) * (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 : Int) = (-741214689582860073182227066396203146957995346356741000229241039180317640453535414697167089530865765029324840247922681448529298910372 : Int) * 1074078050799 * 29137707703179231061767884750651939557911687228761262736890965224454010145247613265539022275085864779110541357717581200755 := rfl
  have hBridge22 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0) = N3.frac (-741214689582860073182227066396203146957995346356741000229241039180317640453535414697167089530865765029324840247922681448529298910372) (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-741214689582860073182227066396203146957995346356741000229241039180317640453535414697167089530865765029324840247922681448529298910372 : Int) * (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 : Int) = (-1482429379165720146364454132792406293915990692713482000458482078360635280907070829394334179061731530058649680495845362897058597820744 : Int) * 1 * 31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) = N3.frac (-1482429379165720146364454132792406293915990692713482000458482078360635280907070829394334179061731530058649680495845362897058597820744) (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2532013063840351318127151471297933991204953819399532282116298720675772624268392793394399851736342950204420179412501719470089678381625864886792484685756740399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25433576977 : Int) * (73263780243076815614167135334042137493622682732882219916050243731353784641835095444324115801933597956001507977156934495472321 : Int) * (2532013063840351318127151471297933991204953819399532282116298720675772624268392793394399851736342950204420179412501719470089678381625864886792484685756740399 : Int) = (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617 : Int) * 1074078050799 * 2357382745096413156190201782358333053264281594658201317850593695414544838368283820284886260666735371728058884921615026410528799354584477545630401 := rfl
  have hBridge32 : ((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) = N3.frac (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617) (2532013063840351318127151471297933991204953819399532282116298720675772624268392793394399851736342950204420179412501719470089678381625864886792484685756740399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1074078050799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25433576977 : Int) * (-25433576977 : Int) * (1153643659208179224538401 : Int) = (646866837844984458529 : Int) * 1074078050799 * 1074078050799 := rfl
  have hBridge37 : (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) = N3.frac (646866837844984458529) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082F01LogY ^ 2) = (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogY) := pow_two q11EdgeS000G004082F01LogY
  have hBridge39 : (q11EdgeS000G004082F01LogY ^ 2) = N3.frac (646866837844984458529) (1153643659208179224538401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153643659208179224538401 - (646866837844984458529 : Int) * 1) * (1153643659208179224538401 : Int) = (1152996792370334240079872 : Int) * 1 * 1153643659208179224538401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2)) = N3.frac (1152996792370334240079872) (1153643659208179224538401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2532013063840351318127151471297933991204953819399532282116298720675772624268392793394399851736342950204420179412501719470089678381625864886792484685756740399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153643659208179224538401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2530593322769600945093021135012075427976743417836501254498776981901464614828521166957263232643493500269817315946580346653927583137688904891640547194833993728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152996792370334240079872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617 : Int) * 1153643659208179224538401 * (2530593322769600945093021135012075427976743417836501254498776981901464614828521166957263232643493500269817315946580346653927583137688904891640547194833993728 : Int) = (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617 : Int) * 2532013063840351318127151471297933991204953819399532282116298720675772624268392793394399851736342950204420179412501719470089678381625864886792484685756740399 * (1152996792370334240079872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))) = N3.frac (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617) (2530593322769600945093021135012075427976743417836501254498776981901464614828521166957263232643493500269817315946580346653927583137688904891640547194833993728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2530593322769600945093021135012075427976743417836501254498776981901464614828521166957263232643493500269817315946580346653927583137688904891640547194833993728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617 : Int) * (1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864 : Int) = (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617 : Int) * 1 * 2530593322769600945093021135012075427976743417836501254498776981901464614828521166957263232643493500269817315946580346653927583137688904891640547194833993728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2)))) = N3.frac (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617) (1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G004082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G004082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G004082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048644473823 : Int) * 549755813888 - (524322236911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G004082F01LogUp - q11EdgeS000G004082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048644473822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524322236911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048644473822 : Int) = (1 : Int) * 1099511627776 * (524322236911 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082F01LogUp - q11EdgeS000G004082F01LogDown) / q11EdgeS000G004082F01LogDown) = N3.frac (1) (1048644473822) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4025943922588001503557079078428301817235728164739888359429872471206875523590829129250191506478285114065618457187741460585793882264505075963973597809963171840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1482429379165720146364454132792406293915990692713482000458482078360635280907070829394334179061731530058649680495845362897058597820744 : Int) * 1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864 - (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617 : Int) * 31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245) * (4025943922588001503557079078428301817235728164739888359429872471206875523590829129250191506478285114065618457187741460585793882264505075963973597809963171840 : Int) = (-190699919898875106261308153733510944801426176550809887828704340572230087491185363847959763613806953128698076044171102924631598343188450213521568321773350553 : Int) * 31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 * 1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) = N3.frac (-190699919898875106261308153733510944801426176550809887828704340572230087491185363847959763613806953128698076044171102924631598343188450213521568321773350553) (4025943922588001503557079078428301817235728164739888359429872471206875523590829129250191506478285114065618457187741460585793882264505075963973597809963171840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4025943922588001503557079078428301817235728164739888359429872471206875523590829129250191506478285114065618457187741460585793882264505075963973597809963171840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (383943931826400900226314456789808446620533768152226291602122542496383240088541901516932631156757842451631398886465211924151790834856517406842574864384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-190699919898875106261308153733510944801426176550809887828704340572230087491185363847959763613806953128698076044171102924631598343188450213521568321773350553 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 4025943922588001503557079078428301817235728164739888359429872471206875523590829129250191506478285114065618457187741460585793882264505075963973597809963171840) * (383943931826400900226314456789808446620533768152226291602122542496383240088541901516932631156757842451631398886465211924151790834856517406842574864384000000000000000000000 : Int) = (1046332053779449914127369495825625751990027046051120669833772568808218343550870774198343855267905612209272753803866887700814185247119316263548909085464895857627850731400887 : Int) * 4025943922588001503557079078428301817235728164739888359429872471206875523590829129250191506478285114065618457187741460585793882264505075963973597809963171840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) + ((q11EdgeS000G004082F01LogK : Rat) * L2.lo)) = N3.frac (1046332053779449914127369495825625751990027046051120669833772568808218343550870774198343855267905612209272753803866887700814185247119316263548909085464895857627850731400887) (383943931826400900226314456789808446620533768152226291602122542496383240088541901516932631156757842451631398886465211924151790834856517406842574864384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1482429379165720146364454132792406293915990692713482000458482078360635280907070829394334179061731530058649680495845362897058597820744 : Int) * 1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864 + (1863359994438305961246955368261937312505670347880008669309506351740998190108393274523359416985940249056534212265100451099941934126353617 : Int) * 31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245) * (44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240 : Int) = (-2097699118887626168743954491457938975528401066280573154240350821942930355551373557705687526444288955199043677296866314736990186916515920771741316150662102893 : Int) * 31296172294581755754163284823957511384850546797649239091757759917675256745826527329457128243296468022304336954450974611639936307153245 * 1265296661384800472546510567506037713988371708918250627249388490950732307414260583478631616321746750134908657973290173326963791568844452445820273597416996864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) = N3.frac (-2097699118887626168743954491457938975528401066280573154240350821942930355551373557705687526444288955199043677296866314736990186916515920771741316150662102893) (44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048644473822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2097699118887626168743954491457938975528401066280573154240350821942930355551373557705687526444288955199043677296866314736990186916515920771741316150662102893 : Int) * 1048644473822 + (1 : Int) * 44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240) * (44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240 : Int) = (-2097699118845395094005095811463936818700515370575322469204391347759757972202810453566788156286089662137761011900748356965179955120237982282698146991070084973 : Int) * 44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240 * 1048644473822 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) + ((q11EdgeS000G004082F01LogUp - q11EdgeS000G004082F01LogDown) / q11EdgeS000G004082F01LogDown)) = N3.frac (-2097699118845395094005095811463936818700515370575322469204391347759757972202810453566788156286089662137761011900748356965179955120237982282698146991070084973) (44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4223383250090409902489459024687892912825871449674489207623347967460215640973960916686258942724336266967945387751117331165669699183421691475268323508224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2097699118845395094005095811463936818700515370575322469204391347759757972202810453566788156286089662137761011900748356965179955120237982282698146991070084973 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240) * (4223383250090409902489459024687892912825871449674489207623347967460215640973960916686258942724336266967945387751117331165669699183421691475268323508224000000000000000000000 : Int) = (11509652591577976524563665487502308271153267863592664852232713508601610892944994827206817480893871000198313601595017065084384698947550568873614381181728672477845456241786403 : Int) * 44285383148468016539127869862711319989593009812138771953728597183275630759499120421752106571261136254721803029065156066443732704909555835603709575909594890240 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) + ((q11EdgeS000G004082F01LogUp - q11EdgeS000G004082F01LogDown) / q11EdgeS000G004082F01LogDown)) + ((q11EdgeS000G004082F01LogK : Rat) * L2.hi)) = N3.frac (11509652591577976524563665487502308271153267863592664852232713508601610892944994827206817480893871000198313601595017065084384698947550568873614381181728672477845456241786403) (4223383250090409902489459024687892912825871449674489207623347967460215640973960916686258942724336266967945387751117331165669699183421691475268323508224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (383943931826400900226314456789808446620533768152226291602122542496383240088541901516932631156757842451631398886465211924151790834856517406842574864384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996412143232 : Int) * 383943931826400900226314456789808446620533768152226291602122542496383240088541901516932631156757842451631398886465211924151790834856517406842574864384000000000000000000000 ≤ (1046332053779449914127369495825625751990027046051120669833772568808218343550870774198343855267905612209272753803866887700814185247119316263548909085464895857627850731400887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381330372062357634306425551368453073091233746155325907412411241888056230857616526004546189626271863796253640892448702407972345586136591734269962677629703714941422180237312 rfl
  have hInt115 : (1046332053779449914127369495825625751990027046051120669833772568808218343550870774198343855267905612209272753803866887700814185247119316263548909085464895857627850731400887 : Int) * 1099511627776 < ((2996412143232 : Int)+1) * 383943931826400900226314456789808446620533768152226291602122542496383240088541901516932631156757842451631398886465211924151790834856517406842574864384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2613559764043265919888905421355373529300021996900384189711300608327009230925375512386441530485978655377757994016509516179445248719925672572612186754296285058577819762687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) + ((q11EdgeS000G004082F01LogK : Rat) * L2.lo))) = N3.frac (2996412143232) 1099511627776 := root129_rdn_cert (2996412143232 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4223383250090409902489459024687892912825871449674489207623347967460215640973960916686258942724336266967945387751117331165669699183421691475268323508224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996412143235 : Int)-1) * 4223383250090409902489459024687892912825871449674489207623347967460215640973960916686258942724336266967945387751117331165669699183421691475268323508224000000000000000000000 < (11509652591577976524563665487502308271153267863592664852232713508601610892944994827206817480893871000198313601595017065084384698947550568873614381181728672477845456241786403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176116767294220050543030921029335517614080823134843203998929999128839340043268096024598374272968811067709505103468286080389795288282521137893480731012889771947392633929727 rfl
  have hInt119 : (11509652591577976524563665487502308271153267863592664852232713508601610892944994827206817480893871000198313601595017065084384698947550568873614381181728672477845456241786403 : Int) * 1099511627776 ≤ (2996412143235 : Int) * 4223383250090409902489459024687892912825871449674489207623347967460215640973960916686258942724336266967945387751117331165669699183421691475268323508224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4047266482796189851946428103658557395211790626539646003624417968331376300930692820661660568451367455900235882647649045085279903895139170337374842777211110228052607366070272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) + ((q11EdgeS000G004082F01LogUp - q11EdgeS000G004082F01LogDown) / q11EdgeS000G004082F01LogDown)) + ((q11EdgeS000G004082F01LogK : Rat) * L2.hi))) = N3.frac (2996412143235) 1099511627776 := root129_rup_cert (2996412143235 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082F01LogPositive.lo = N3.frac (23409469869) (8589934592) := rfl
  have hBridge122 : q11EdgeS000G004082F01LogPositive.hi = N3.frac (2996412143235) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996412143232 : Int) * 8589934592 = (23409469869 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) + ((q11EdgeS000G004082F01LogK : Rat) * L2.lo))) = q11EdgeS000G004082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996412143235 : Int) * 1099511627776 = (2996412143235 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082F01LogY * q11EdgeS000G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F01LogY) * q11EdgeS000G004082F01LogP6) / ((1 : Rat) - (q11EdgeS000G004082F01LogY ^ 2))))) + ((q11EdgeS000G004082F01LogUp - q11EdgeS000G004082F01LogDown) / q11EdgeS000G004082F01LogDown)) + ((q11EdgeS000G004082F01LogK : Rat) * L2.hi))) = q11EdgeS000G004082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082F01LogValue : QI := ⟨((23409469869 : Rat) / 8589934592), ((2996412143235 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F01LogValue_exact : logI q11EdgeS000G004082F01LogArgument = q11EdgeS000G004082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082F01LogArgument q11EdgeS000G004082F01LogK q11EdgeS000G004082F01LogPositive q11EdgeS000G004082F01LogValue q11EdgeS000G004082F01LogK_exact q11EdgeS000G004082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F01LogArgument = N3.frac (38150372646877186226737815642811259357881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (38150372646877186226737815642811259357881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38150372646877186226737815642811259357880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F01LogPositive.lo = N3.frac (23409469869) (8589934592) := rfl
  have hBridge10 : q11EdgeS000G004082F01LogPositive.hi = N3.frac (2996412143235) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082F01LogValue.lo = N3.frac (23409469869) (8589934592) := rfl
  have hBridge12 : q11EdgeS000G004082F01LogValue.hi = N3.frac (2996412143235) (1099511627776) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23409469869 : Int) * 8589934592 = (23409469869 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS000G004082F01LogPositive.lo = q11EdgeS000G004082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996412143235 : Int) * 1099511627776 = (2996412143235 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082F01LogPositive.hi = q11EdgeS000G004082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082F01AtanMagnitude : Rat := ((195320803984421909141 : Rat) / 395193315000000000)
def q11EdgeS000G004082F01AtanReduced : Rat := ((395193315000000000 : Rat) / 195320803984421909141)
def q11EdgeS000G004082F01AtanRatio : Rat := ((395193315000000000 : Rat) / 195320803984421909141)
def q11EdgeS000G004082F01AtanDown : Rat := ((1112322999 : Rat) / 549755813888)
def q11EdgeS000G004082F01AtanUp : Rat := ((2224645999 : Rat) / 1099511627776)
def q11EdgeS000G004082F01AtanIndex : Nat := 0
theorem q11EdgeS000G004082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082F01AtanArgument = q11EdgeS000G004082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082F01AtanArgument = N3.frac (195320803984421909141) (395193315000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (0 : Int) * 395193315000000000 ≤ (195320803984421909141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195320803984421909141 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082F01AtanMagnitude = N3.frac (195320803984421909141) (395193315000000000) := rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195320803984421909141 : Int) * 395193315000000000 = (195320803984421909141 : Int) * 395193315000000000 := rfl
  have hBridge11 : q11EdgeS000G004082F01AtanArgument = q11EdgeS000G004082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082F01AtanMagnitude = q11EdgeS000G004082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G004082F01AtanMagnitude = N3.frac (195320803984421909141) (395193315000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (1 : Int) * 395193315000000000 < (195320803984421909141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194925610669421909140 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 395193315000000000 * (195320803984421909141 : Int) = (395193315000000000 : Int) * 1 * (195320803984421909141 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082F01AtanMagnitude) = N3.frac (395193315000000000) (195320803984421909141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082F01AtanReduced = N3.frac (395193315000000000) (195320803984421909141) := rfl
  have hInt14 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (395193315000000000 : Int) * 195320803984421909141 = (395193315000000000 : Int) * 195320803984421909141 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082F01AtanMagnitude) = q11EdgeS000G004082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082F01AtanIndex_exact : atIdx q11EdgeS000G004082F01AtanReduced = q11EdgeS000G004082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G004082F01AtanReduced = N3.frac (395193315000000000) (195320803984421909141) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (195320803984421909141 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195320803984421909140 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (395193315000000000 : Int) * 8 < (1 : Int) * 195320803984421909141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192159257464421909140 rfl
  have hBridge13 : q11EdgeS000G004082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082F01AtanIndex]
theorem q11EdgeS000G004082F01AtanRatio_exact : (q11EdgeS000G004082F01AtanReduced - (q11EdgeS000G004082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082F01AtanReduced * ((q11EdgeS000G004082F01AtanIndex : Rat) / 4)) = q11EdgeS000G004082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G004082F01AtanReduced = N3.frac (395193315000000000) (195320803984421909141) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((395193315000000000 : Int) * 1 - (0 : Int) * 195320803984421909141) * (195320803984421909141 : Int) = (395193315000000000 : Int) * 195320803984421909141 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082F01AtanReduced - ((q11EdgeS000G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (395193315000000000) (195320803984421909141) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395193315000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 195320803984421909141 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082F01AtanReduced * ((q11EdgeS000G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082F01AtanReduced * ((q11EdgeS000G004082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395193315000000000 : Int) * 1 * (195320803984421909141 : Int) = (395193315000000000 : Int) * 195320803984421909141 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F01AtanReduced - ((q11EdgeS000G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F01AtanReduced * ((q11EdgeS000G004082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395193315000000000) (195320803984421909141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082F01AtanRatio = N3.frac (395193315000000000) (195320803984421909141) := rfl
  have hInt35 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (195320803984421909141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395193315000000000 : Int) * 195320803984421909141 = (395193315000000000 : Int) * 195320803984421909141 := rfl
  have hBridge38 : ((q11EdgeS000G004082F01AtanReduced - ((q11EdgeS000G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F01AtanReduced * ((q11EdgeS000G004082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082F01AtanDown_exact : rdn q11EdgeS000G004082F01AtanRatio = q11EdgeS000G004082F01AtanDown := by
  have hBridge1 : q11EdgeS000G004082F01AtanRatio = N3.frac (395193315000000000) (195320803984421909141) := rfl
  have hInt2 : 0 < (195320803984421909141 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2224645998 : Int) * 195320803984421909141 ≤ (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151756862925954732282 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 < ((2224645998 : Int)+1) * 195320803984421909141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43563941058467176858 rfl
  have hBridge5 : (rdn q11EdgeS000G004082F01AtanRatio) = N3.frac (2224645998) 1099511627776 := root129_rdn_cert (2224645998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2224645998 : Int) * 549755813888 = (1112322999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082F01AtanRatio) = q11EdgeS000G004082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082F01AtanUp_exact : rup q11EdgeS000G004082F01AtanRatio = q11EdgeS000G004082F01AtanUp := by
  have hBridge1 : q11EdgeS000G004082F01AtanRatio = N3.frac (395193315000000000) (195320803984421909141) := rfl
  have hInt2 : 0 < (195320803984421909141 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2224645999 : Int)-1) * 195320803984421909141 < (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151756862925954732281 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 ≤ (2224645999 : Int) * 195320803984421909141 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43563941058467176859 rfl
  have hBridge5 : (rup q11EdgeS000G004082F01AtanRatio) = N3.frac (2224645999) 1099511627776 := root129_rup_cert (2224645999 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F01AtanUp = N3.frac (2224645999) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2224645999 : Int) * 1099511627776 = (2224645999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082F01AtanRatio) = q11EdgeS000G004082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082F01AtanH0 : Rat := ((970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G004082F01AtanH1 : Rat := ((3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G004082F01AtanH2 : Rat := ((2125731658933745429252064872158070988488623606196161595547637895925308813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G004082F01AtanH3 : Rat := ((1004779176414418893217586642270263487609548640871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G004082F01AtanH4 : Rat := ((3324534868578143291255975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G004082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F01AtanP1 : Rat := ((1237262454104354001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G004082F01AtanP2 : Rat := ((1530818380336328690734846665524708001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G004082F01AtanP3 : Rat := ((1894024106042978404041639073230090298619706498261062001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G004082F01AtanP4 : Rat := ((2343404913575540683109594952345286837401302791050479454542651816313416001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G004082F01AtanP5 : Rat := ((2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G004082F01AtanP6 : Rat := ((3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G004082F01AtanH6_exact : hsum (-q11EdgeS000G004082F01AtanDown ^ 2) 6 0 = q11EdgeS000G004082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge8 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (-1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082F01AtanH5_exact : hsum (-q11EdgeS000G004082F01AtanDown ^ 2) 5 1 = q11EdgeS000G004082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge8 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (-1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1237262454104354001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH6)) = q11EdgeS000G004082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F01AtanDown ^ 2) 5 0 q11EdgeS000G004082F01AtanH6 q11EdgeS000G004082F01AtanH5 q11EdgeS000G004082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f744bca1bde7a75 : q11EdgeS000G004082F01AtanH4 = N3.frac (3324534868578143291255975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanH4_exact : hsum (-q11EdgeS000G004082F01AtanDown ^ 2) 4 2 = q11EdgeS000G004082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge8 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (-1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F01AtanH4 = N3.frac (3324534868578143291255975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f744bca1bde7a75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1237262454104354001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1237262454104354001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH5) = N3.frac (-1237262454104354001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1237262454104354001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324534868578143291255975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH5)) = N3.frac (3324534868578143291255975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324534868578143291255975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324534868578143291255975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH5)) = q11EdgeS000G004082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F01AtanDown ^ 2) 4 1 q11EdgeS000G004082F01AtanH5 q11EdgeS000G004082F01AtanH4 q11EdgeS000G004082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7fc2c1941d3076fd : q11EdgeS000G004082F01AtanH3 = N3.frac (1004779176414418893217586642270263487609548640871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanH3_exact : hsum (-q11EdgeS000G004082F01AtanDown ^ 2) 3 3 = q11EdgeS000G004082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge8 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (-1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F01AtanH3 = N3.frac (1004779176414418893217586642270263487609548640871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7fc2c1941d3076fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F01AtanH4 = N3.frac (3324534868578143291255975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f744bca1bde7a75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1237262454104354001 : Int) * (3324534868578143291255975 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-457035796694721063811460311584057700711775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH4) = N3.frac (-457035796694721063811460311584057700711775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-457035796694721063811460311584057700711775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004779176414418893217586642270263487609548640871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH4)) = N3.frac (1004779176414418893217586642270263487609548640871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004779176414418893217586642270263487609548640871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004779176414418893217586642270263487609548640871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH4)) = q11EdgeS000G004082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F01AtanDown ^ 2) 3 2 q11EdgeS000G004082F01AtanH4 q11EdgeS000G004082F01AtanH3 q11EdgeS000G004082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_783ed72438cde9e2 : q11EdgeS000G004082F01AtanH2 = N3.frac (2125731658933745429252064872158070988488623606196161595547637895925308813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanH2_exact : hsum (-q11EdgeS000G004082F01AtanDown ^ 2) 2 4 = q11EdgeS000G004082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge8 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (-1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F01AtanH2 = N3.frac (2125731658933745429252064872158070988488623606196161595547637895925308813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_783ed72438cde9e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F01AtanH3 = N3.frac (1004779176414418893217586642270263487609548640871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7fc2c1941d3076fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1237262454104354001 : Int) * (1004779176414418893217586642270263487609548640871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1243175549643455567986684650570173263591446463492688483913000974871 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH3) = N3.frac (-1243175549643455567986684650570173263591446463492688483913000974871) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1243175549643455567986684650570173263591446463492688483913000974871 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125731658933745429252064872158070988488623606196161595547637895925308813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH3)) = N3.frac (2125731658933745429252064872158070988488623606196161595547637895925308813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125731658933745429252064872158070988488623606196161595547637895925308813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125731658933745429252064872158070988488623606196161595547637895925308813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH3)) = q11EdgeS000G004082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F01AtanDown ^ 2) 2 3 q11EdgeS000G004082F01AtanH3 q11EdgeS000G004082F01AtanH2 q11EdgeS000G004082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f7ef2c6aba2869f : q11EdgeS000G004082F01AtanH1 = N3.frac (3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanH1_exact : hsum (-q11EdgeS000G004082F01AtanDown ^ 2) 1 5 = q11EdgeS000G004082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge8 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (-1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F01AtanH1 = N3.frac (3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f7ef2c6aba2869f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F01AtanH2 = N3.frac (2125731658933745429252064872158070988488623606196161595547637895925308813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_783ed72438cde9e2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1237262454104354001 : Int) * (2125731658933745429252064872158070988488623606196161595547637895925308813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2630087969099685496869796897751406594044888406175405317377443790353883983219234673797110813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH2) = N3.frac (-2630087969099685496869796897751406594044888406175405317377443790353883983219234673797110813) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2630087969099685496869796897751406594044888406175405317377443790353883983219234673797110813 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH2)) = N3.frac (3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH2)) = q11EdgeS000G004082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F01AtanDown ^ 2) 1 4 q11EdgeS000G004082F01AtanH2 q11EdgeS000G004082F01AtanH1 q11EdgeS000G004082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_47fda319f13f49af : q11EdgeS000G004082F01AtanH0 = N3.frac (970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanH0_exact : hsum (-q11EdgeS000G004082F01AtanDown ^ 2) 0 6 = q11EdgeS000G004082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge8 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (-1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F01AtanH0 = N3.frac (970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_47fda319f13f49af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F01AtanH1 = N3.frac (3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f7ef2c6aba2869f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1237262454104354001 : Int) * (3212316362976523879545397503403359730631941463410216303587215910682514072822841794478948934724521 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1324826142205302248183435818456306167594002190179000260850592978744549603120300976709552305253948232682575199719507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH1) = N3.frac (-1324826142205302248183435818456306167594002190179000260850592978744549603120300976709552305253948232682575199719507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1324826142205302248183435818456306167594002190179000260850592978744549603120300976709552305253948232682575199719507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH1)) = N3.frac (970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F01AtanDown ^ 2)) * q11EdgeS000G004082F01AtanH1)) = q11EdgeS000G004082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F01AtanDown ^ 2) 0 5 q11EdgeS000G004082F01AtanH1 q11EdgeS000G004082F01AtanH0 q11EdgeS000G004082F01AtanH1_exact hBridge33
theorem q11EdgeS000G004082F01AtanP0_exact : (q11EdgeS000G004082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e2f65193e927894a : q11EdgeS000G004082F01AtanP1 = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanP1_exact : (q11EdgeS000G004082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G004082F01AtanP1 = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e2f65193e927894a
  have hBridge2 : q11EdgeS000G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge10 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1237262454104354001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F01AtanP0 * (q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1237262454104354001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1237262454104354001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F01AtanP0 * (q11EdgeS000G004082F01AtanDown ^ 2)) = q11EdgeS000G004082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01AtanDown ^ 2) 0 q11EdgeS000G004082F01AtanP0 q11EdgeS000G004082F01AtanP1 q11EdgeS000G004082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6e8206476db1ed3 : q11EdgeS000G004082F01AtanP2 = N3.frac (1530818380336328690734846665524708001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanP2_exact : (q11EdgeS000G004082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G004082F01AtanP2 = N3.frac (1530818380336328690734846665524708001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c6e8206476db1ed3
  have hBridge2 : q11EdgeS000G004082F01AtanP1 = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e2f65193e927894a
  have hBridge3 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge10 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1237262454104354001 : Int) * (1237262454104354001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1530818380336328690734846665524708001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F01AtanP1 * (q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (1530818380336328690734846665524708001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1530818380336328690734846665524708001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1530818380336328690734846665524708001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F01AtanP1 * (q11EdgeS000G004082F01AtanDown ^ 2)) = q11EdgeS000G004082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01AtanDown ^ 2) 1 q11EdgeS000G004082F01AtanP1 q11EdgeS000G004082F01AtanP2 q11EdgeS000G004082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e0e01068b90d5c9 : q11EdgeS000G004082F01AtanP3 = N3.frac (1894024106042978404041639073230090298619706498261062001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanP3_exact : (q11EdgeS000G004082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G004082F01AtanP3 = N3.frac (1894024106042978404041639073230090298619706498261062001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3e0e01068b90d5c9
  have hBridge2 : q11EdgeS000G004082F01AtanP2 = N3.frac (1530818380336328690734846665524708001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c6e8206476db1ed3
  have hBridge3 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge10 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1530818380336328690734846665524708001 : Int) * (1237262454104354001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1894024106042978404041639073230090298619706498261062001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F01AtanP2 * (q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (1894024106042978404041639073230090298619706498261062001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1894024106042978404041639073230090298619706498261062001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1894024106042978404041639073230090298619706498261062001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F01AtanP2 * (q11EdgeS000G004082F01AtanDown ^ 2)) = q11EdgeS000G004082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01AtanDown ^ 2) 2 q11EdgeS000G004082F01AtanP2 q11EdgeS000G004082F01AtanP3 q11EdgeS000G004082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f0ca0c7e9195eaf : q11EdgeS000G004082F01AtanP4 = N3.frac (2343404913575540683109594952345286837401302791050479454542651816313416001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanP4_exact : (q11EdgeS000G004082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G004082F01AtanP4 = N3.frac (2343404913575540683109594952345286837401302791050479454542651816313416001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f0ca0c7e9195eaf
  have hBridge2 : q11EdgeS000G004082F01AtanP3 = N3.frac (1894024106042978404041639073230090298619706498261062001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3e0e01068b90d5c9
  have hBridge3 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge10 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1894024106042978404041639073230090298619706498261062001 : Int) * (1237262454104354001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2343404913575540683109594952345286837401302791050479454542651816313416001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F01AtanP3 * (q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (2343404913575540683109594952345286837401302791050479454542651816313416001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2343404913575540683109594952345286837401302791050479454542651816313416001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2343404913575540683109594952345286837401302791050479454542651816313416001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F01AtanP3 * (q11EdgeS000G004082F01AtanDown ^ 2)) = q11EdgeS000G004082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01AtanDown ^ 2) 3 q11EdgeS000G004082F01AtanP3 q11EdgeS000G004082F01AtanP4 q11EdgeS000G004082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7034f4b7683143e1 : q11EdgeS000G004082F01AtanP5 = N3.frac (2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanP5_exact : (q11EdgeS000G004082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G004082F01AtanP5 = N3.frac (2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7034f4b7683143e1
  have hBridge2 : q11EdgeS000G004082F01AtanP4 = N3.frac (2343404913575540683109594952345286837401302791050479454542651816313416001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f0ca0c7e9195eaf
  have hBridge3 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge10 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2343404913575540683109594952345286837401302791050479454542651816313416001 : Int) * (1237262454104354001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F01AtanP4 * (q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F01AtanP4 * (q11EdgeS000G004082F01AtanDown ^ 2)) = q11EdgeS000G004082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01AtanDown ^ 2) 4 q11EdgeS000G004082F01AtanP4 q11EdgeS000G004082F01AtanP5 q11EdgeS000G004082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8fe7a17051a93f30 : q11EdgeS000G004082F01AtanP6 = N3.frac (3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanP6_exact : (q11EdgeS000G004082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G004082F01AtanP6 = N3.frac (3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fe7a17051a93f30
  have hBridge2 : q11EdgeS000G004082F01AtanP5 = N3.frac (2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7034f4b7683143e1
  have hBridge3 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1112322999 : Int) * (1112322999 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1237262454104354001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F01AtanDown ^ 2) = (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanDown) := pow_two q11EdgeS000G004082F01AtanDown
  have hBridge10 : (q11EdgeS000G004082F01AtanDown ^ 2) = N3.frac (1237262454104354001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2899406914330675058655680687705502002543669889027627836662607357969317656702348483681770001 : Int) * (1237262454104354001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F01AtanP5 * (q11EdgeS000G004082F01AtanDown ^ 2)) = N3.frac (3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F01AtanP5 * (q11EdgeS000G004082F01AtanDown ^ 2)) = q11EdgeS000G004082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F01AtanDown ^ 2) 5 q11EdgeS000G004082F01AtanP5 q11EdgeS000G004082F01AtanP6 q11EdgeS000G004082F01AtanP5_exact hBridge19
def q11EdgeS000G004082F01AtanSeries : QI := ⟨((4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Rat) / (5005 * 2 ^ 507)), ((4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G004082F01AtanShifted : QI := ⟨((4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Rat) / (5005 * 2 ^ 507)), ((4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G004082F01AtanPositive : QI := ⟨((62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G004082F01AtanValue : QI := ⟨((1724884183215 : Rat) / 1099511627776), ((1724884183217 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0c78388e6a224744 : q11EdgeS000G004082F01AtanSeries.lo = N3.frac (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0011fa3a4920651 : q11EdgeS000G004082F01AtanSeries.hi = N3.frac (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanSeries_exact : atser q11EdgeS000G004082F01AtanRatio = q11EdgeS000G004082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082F01AtanRatio q11EdgeS000G004082F01AtanDown q11EdgeS000G004082F01AtanUp q11EdgeS000G004082F01AtanH0 q11EdgeS000G004082F01AtanP6 q11EdgeS000G004082F01AtanSeries
    q11EdgeS000G004082F01AtanDown_exact q11EdgeS000G004082F01AtanUp_exact q11EdgeS000G004082F01AtanH0_exact q11EdgeS000G004082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F01AtanDown = N3.frac (1112322999) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G004082F01AtanUp = N3.frac (2224645999) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082F01AtanH0 = N3.frac (970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_47fda319f13f49af
  have hBridge7 : q11EdgeS000G004082F01AtanP6 = N3.frac (3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fe7a17051a93f30
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1112322999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1112322999 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1112322999 : Int) * (970864107853017762488307364631720187850997181622078426897985098887635839900088149164270810968059067441242631105960226733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (1079914476068528168771263750260941529879264550202417960420369052252006661457549910442761052104153555105386259718432366174370532267 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanH0) = N3.frac (1079914476068528168771263750260941529879264550202417960420369052252006661457549910442761052104153555105386259718432366174370532267) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1112322999 : Int) * (3587327314271903502586391608112546998109595892743174621131147714054291985533214765200120236869318364366124001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3990266676605539205435499370124181006465713034094170331357286997608864510169970061738478577035070574137501782798198999 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanP6) = N3.frac (3990266676605539205435499370124181006465713034094170331357286997608864510169970061738478577035070574137501782798198999) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3990266676605539205435499370124181006465713034094170331357286997608864510169970061738478577035070574137501782798198999 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3990266676605539205435499370124181006465713034094170331357286997608864510169970061738478577035070574137501782798198999 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanP6) / (13 : Rat)) = N3.frac (3990266676605539205435499370124181006465713034094170331357286997608864510169970061738478577035070574137501782798198999) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1079914476068528168771263750260941529879264550202417960420369052252006661457549910442761052104153555105386259718432366174370532267 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3990266676605539205435499370124181006465713034094170331357286997608864510169970061738478577035070574137501782798198999 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanH0) - ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanP6) / (13 : Rat))) = N3.frac (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1079914476068528168771263750260941529879264550202417960420369052252006661457549910442761052104153555105386259718432366174370532267 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3990266676605539205435499370124181006465713034094170331357286997608864510169970061738478577035070574137501782798198999 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (4242993602558256844140772064749263186169012175411592367629989202495679263167138716261710064010648123808009533689636369001313350929318406581902615276202839 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanH0) + ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanP6) / (13 : Rat))) = N3.frac (4242993602558256844140772064749263186169012175411592367629989202495679263167138716261710064010648123808009533689636369001313350929318406581902615276202839) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2224645999 : Int) * 549755813888 - (1112322999 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G004082F01AtanUp - q11EdgeS000G004082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((4242993602558256844140772064749263186169012175411592367629989202495679263167138716261710064010648123808009533689636369001313350929318406581902615276202839 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanH0) + ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F01AtanUp - q11EdgeS000G004082F01AtanDown)) = N3.frac (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082F01AtanSeries.lo = N3.frac (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c78388e6a224744
  have hBridge52 : q11EdgeS000G004082F01AtanSeries.hi = N3.frac (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0011fa3a4920651
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanH0) - ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanP6) / (13 : Rat))) = q11EdgeS000G004082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanH0) + ((q11EdgeS000G004082F01AtanDown * q11EdgeS000G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F01AtanUp - q11EdgeS000G004082F01AtanDown)) = q11EdgeS000G004082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_765e48c88b45ff3c : q11EdgeS000G004082F01AtanShifted.lo = N3.frac (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_392050f0a2861995 : q11EdgeS000G004082F01AtanShifted.hi = N3.frac (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanShifted_exact : atanS q11EdgeS000G004082F01AtanReduced = q11EdgeS000G004082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082F01AtanReduced q11EdgeS000G004082F01AtanRatio q11EdgeS000G004082F01AtanIndex q11EdgeS000G004082F01AtanSeries q11EdgeS000G004082F01AtanShifted
    q11EdgeS000G004082F01AtanIndex_exact q11EdgeS000G004082F01AtanRatio_exact q11EdgeS000G004082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F01AtanSeries.lo = N3.frac (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c78388e6a224744
  have hBridge5 : q11EdgeS000G004082F01AtanSeries.hi = N3.frac (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0011fa3a4920651
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082F01AtanSeries.lo) = N3.frac (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082F01AtanSeries.hi) = N3.frac (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082F01AtanShifted.lo = N3.frac (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_765e48c88b45ff3c
  have hBridge17 : q11EdgeS000G004082F01AtanShifted.hi = N3.frac (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_392050f0a2861995
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082F01AtanSeries.lo) = q11EdgeS000G004082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082F01AtanSeries.hi) = q11EdgeS000G004082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ab650863e013bc0 : q11EdgeS000G004082F01AtanPositive.lo = N3.frac (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ec85347281bf409 : q11EdgeS000G004082F01AtanPositive.hi = N3.frac (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F01AtanPositive_exact : atanP q11EdgeS000G004082F01AtanMagnitude = q11EdgeS000G004082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082F01AtanMagnitude q11EdgeS000G004082F01AtanReduced q11EdgeS000G004082F01AtanShifted q11EdgeS000G004082F01AtanPositive
    q11EdgeS000G004082F01AtanReduced_exact q11EdgeS000G004082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F01AtanMagnitude = N3.frac (195320803984421909141) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (1 : Int) * 395193315000000000 < (195320803984421909141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194925610669421909140 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082F01AtanShifted.lo = N3.frac (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_765e48c88b45ff3c
  have hBridge24 : q11EdgeS000G004082F01AtanShifted.hi = N3.frac (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_392050f0a2861995
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (4242993604465526313663665267638044208521892712554137985798712421495933240574973866749127901986982602059080983354545278945483290820885437621311534704667479 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F01AtanShifted.hi) = N3.frac (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (4242993602558256844140772064749260113663671189146404182295474206876304284568102463750554918899659964982336702812688830372809033924976320705529860662973609 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F01AtanShifted.lo) = N3.frac (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082F01AtanPositive.lo = N3.frac (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ab650863e013bc0
  have hBridge46 : q11EdgeS000G004082F01AtanPositive.hi = N3.frac (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ec85347281bf409
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F01AtanShifted.hi) = q11EdgeS000G004082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F01AtanShifted.lo) = q11EdgeS000G004082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082F01AtanValue_exact : atanI q11EdgeS000G004082F01AtanArgument = q11EdgeS000G004082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082F01AtanArgument q11EdgeS000G004082F01AtanMagnitude q11EdgeS000G004082F01AtanPositive q11EdgeS000G004082F01AtanValue
    q11EdgeS000G004082F01AtanMagnitude_exact q11EdgeS000G004082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F01AtanArgument = N3.frac (195320803984421909141) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (0 : Int) * 395193315000000000 ≤ (195320803984421909141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195320803984421909141 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F01AtanPositive.lo = N3.frac (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ab650863e013bc0
  have hBridge10 : q11EdgeS000G004082F01AtanPositive.hi = N3.frac (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ec85347281bf409
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1724884183215 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21271020023348790601125815476206931122259444494925352279369061574695333153432472191360324307728537547599817142914340562475458377313005959856259753948851749133473697234944 rfl
  have hInt13 : (62748316595266652284288251360276471513097502321497342326321438612084890065068654697287397303979604438112925653303063823561316693986403387244544610596307375574452500358469 : Int) * 1099511627776 < ((1724884183215 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18727319802139954661120313509686950120036193787412390082359144717592629861717420746117133729603372380476813360158018215359337445470578982116175013103948250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G004082F01AtanPositive.lo) = N3.frac (1724884183215) 1099511627776 := root129_rdn_cert (1724884183215 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1724884183217 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21271020243241989250429570301614386118714751363006391734491055199608047428326531790752033361894142243460052293245546863110273362756166230289612350082823023354471207927807 rfl
  have hInt17 : (62748316595303030562639238184275908954596916207763781752893925222812291304266953157547485437977154947971607046741025261640357116111138447676454293637106973524976295287483 : Int) * 1099511627776 ≤ (1724884183217 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18727319582246756011816558684279495123580886919331350627237151092679915586823361146725424675437767684616578209826811914724522460027418711682822416969976976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G004082F01AtanPositive.hi) = N3.frac (1724884183217) 1099511627776 := root129_rup_cert (1724884183217 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082F01AtanValue.lo = N3.frac (1724884183215) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G004082F01AtanValue.hi = N3.frac (1724884183217) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724884183215 : Int) * 1099511627776 = (1724884183215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082F01AtanPositive.lo) = q11EdgeS000G004082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724884183217 : Int) * 1099511627776 = (1724884183217 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082F01AtanPositive.hi) = q11EdgeS000G004082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082F01 : EV := ⟨⟨((196385115567 : Rat) / 137438953472), ((1571080924543 : Rat) / 1099511627776)⟩, ⟨((23409469869 : Rat) / 17179869184), ((2996412143235 : Rat) / 2199023255552)⟩, ⟨((1724884183215 : Rat) / 1099511627776), ((1724884183217 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G004082F01AtU_exact : edge q11EdgeS000G004082F01U q11EdgeS000G004082Y = q11EdgeS000G004082F01 := by
  refine q11Edge082_exact q11EdgeS000G004082F01U q11EdgeS000G004082Y q11EdgeS000G004082F01LogArgument q11EdgeS000G004082F01AtanArgument q11EdgeS000G004082F01LogValue q11EdgeS000G004082F01AtanValue q11EdgeS000G004082F01
    q11EdgeS000G004082F01LogArgument_exact q11EdgeS000G004082F01AtanArgument_exact q11EdgeS000G004082F01LogValue_exact q11EdgeS000G004082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F01U = N3.frac (195320803984421909141) (50000595632258045000) := rfl
  have hBridge5 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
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
  have hInt17 : 0 < (50000595632258045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000595632258044999 rfl
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (195320803984421909141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195320803984421909141 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082F01LogValue.lo = N3.frac (23409469869) (8589934592) := rfl
  have hBridge25 : q11EdgeS000G004082F01LogValue.hi = N3.frac (2996412143235) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (23409469869 : Int) * (17179869184 : Int) = (23409469869 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.lo) = N3.frac (23409469869) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996412143235 : Int) * (2199023255552 : Int) = (2996412143235 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.hi) = N3.frac (2996412143235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082F01AtanValue.lo = N3.frac (1724884183215) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G004082F01AtanValue.hi = N3.frac (1724884183217) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((23409469869 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (6229600685 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.lo) - (1 : Rat)) = N3.frac (6229600685) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171800738416854996726317056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (195320803984421909141 : Int) * (6229600685 : Int) * (171800738416854996726317056000 : Int) = (243354122859221090902756272317 : Int) * 50000595632258045000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS000G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.lo) - (1 : Rat))) = N3.frac (243354122859221090902756272317) (171800738416854996726317056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (1724884183215 : Int) * (171800738416854996726317056 : Int) = (2130195932361885024140625 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082F01AtanValue.lo) = N3.frac (2130195932361885024140625) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171800738416854996726317056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171800738416854996726317056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((243354122859221090902756272317 : Int) * 171800738416854996726317056 + (2130195932361885024140625 : Int) * 171800738416854996726317056000) * (171800738416854996726317056000 : Int) = (245484318791582975926896897317 : Int) * 171800738416854996726317056000 * 171800738416854996726317056 := rfl
  have hBridge57 : ((q11EdgeS000G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F01AtanValue.lo)) = N3.frac (245484318791582975926896897317) (171800738416854996726317056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996412143235 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797388887683 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.hi) - (1 : Rat)) = N3.frac (797388887683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (195320803984421909141 : Int) * (797388887683 : Int) * (109952472586787197904842915840000 : Int) = (155746638630487460589717280010303 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.hi) - (1 : Rat))) = N3.frac (155746638630487460589717280010303) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (1724884183217 : Int) * (171800738416854996726317056 : Int) = (2130195932364354982359375 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082F01AtanValue.hi) = N3.frac (2130195932364354982359375) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((155746638630487460589717280010303 : Int) * 171800738416854996726317056 + (2130195932364354982359375 : Int) * 109952472586787197904842915840000) * (109952472586787197904842915840000 : Int) = (157109964027200647778427280010303 : Int) * 109952472586787197904842915840000 * 171800738416854996726317056 := rfl
  have hBridge77 : ((q11EdgeS000G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F01AtanValue.hi)) = N3.frac (157109964027200647778427280010303) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171800738416854996726317056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1571080924536 : Int) * 171800738416854996726317056000 ≤ (245484318791582975926896897317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95861926919176246792911060992 rfl
  have hInt80 : (245484318791582975926896897317 : Int) * 1099511627776 < ((1571080924536 : Int)+1) * 171800738416854996726317056000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75938811497678749933405995007 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F01AtanValue.lo))) = N3.frac (1571080924536) 1099511627776 := root129_rdn_cert (1571080924536 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (109952472586787197904842915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1571080924543 : Int)-1) * 109952472586787197904842915840000 < (157109964027200647778427280010303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47647361670083264186101035696127 rfl
  have hInt84 : (157109964027200647778427280010303 : Int) * 1099511627776 ≤ (1571080924543 : Int) * 109952472586787197904842915840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62305110916703933718741880143872 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F01AtanValue.hi))) = N3.frac (1571080924543) 1099511627776 := root129_rup_cert (1571080924543 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082F01.g.lo = N3.frac (196385115567) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1571080924536 : Int) * 137438953472 = (196385115567 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F01AtanValue.lo))) = q11EdgeS000G004082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082F01.g.hi = N3.frac (1571080924543) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1571080924543 : Int) * 1099511627776 = (1571080924543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F01AtanValue.hi))) = q11EdgeS000G004082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082F01.l.lo = N3.frac (23409469869) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23409469869 : Int) * 17179869184 = (23409469869 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.lo) = q11EdgeS000G004082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082F01.l.hi = N3.frac (2996412143235) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996412143235 : Int) * 2199023255552 = (2996412143235 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F01LogValue.hi) = q11EdgeS000G004082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082F01.a.lo = N3.frac (1724884183215) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724884183215 : Int) * 1099511627776 = (1724884183215 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G004082F01AtanValue.lo = q11EdgeS000G004082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082F01.a.hi = N3.frac (1724884183217) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724884183217 : Int) * 1099511627776 = (1724884183217 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G004082F01AtanValue.hi = q11EdgeS000G004082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082F01_exact : edge (q11EdgeS000G004082X + frequencyEdge 1) q11EdgeS000G004082Y = q11EdgeS000G004082F01 := by
  rw [q11EdgeS000G004082F01U_exact]
  exact q11EdgeS000G004082F01AtU_exact

end Li2Lean.P0.Q11Data
end
