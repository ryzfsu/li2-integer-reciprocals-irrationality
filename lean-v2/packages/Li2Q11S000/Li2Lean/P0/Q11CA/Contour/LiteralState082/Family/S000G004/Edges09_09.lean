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
def q11EdgeS000G004082F00U : Rat := ((145320208352163864141 : Rat) / 50000595632258045000)
def q11EdgeS000G004082F00LogArgument : Rat := ((21118119133272536787352109862720705667881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082F00AtanArgument : Rat := ((48440069450721288047 : Rat) / 131731105000000000)
theorem q11EdgeS000G004082F00U_exact : q11EdgeS000G004082X + frequencyEdge 0 = q11EdgeS000G004082F00U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 2 + (1 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (145320208352163864141 : Int) * 50000595632258045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G004082X + frequencyEdge 0) = N3.frac (145320208352163864141) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082F00U = N3.frac (145320208352163864141) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (145320208352163864141 : Int) * 50000595632258045000 = (145320208352163864141 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X + frequencyEdge 0) = q11EdgeS000G004082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082F00LogArgument_exact : q11EdgeS000G004082F00U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082F00LogArgument := by
  have hBridge1 : q11EdgeS000G004082F00U = N3.frac (145320208352163864141) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (145320208352163864141 : Int) * (145320208352163864141 : Int) * (2500059563580582286823785467222025000000 : Int) = (21117962955516316098127109862720705667881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082F00U * q11EdgeS000G004082F00U) = N3.frac (21117962955516316098127109862720705667881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00U ^ 2) = (q11EdgeS000G004082F00U * q11EdgeS000G004082F00U) := pow_two q11EdgeS000G004082F00U
  have hBridge8 : (q11EdgeS000G004082F00U ^ 2) = N3.frac (21117962955516316098127109862720705667881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((21117962955516316098127109862720705667881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (21118119133272536787352109862720705667881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082F00U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (21118119133272536787352109862720705667881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082F00LogArgument = N3.frac (21118119133272536787352109862720705667881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21118119133272536787352109862720705667881 : Int) * 2500059563580582286823785467222025000000 = (21118119133272536787352109862720705667881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082F00U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082F00AtanArgument_exact : q11EdgeS000G004082F00U / q11EdgeS000G004082Y = q11EdgeS000G004082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G004082F00U = N3.frac (145320208352163864141) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (145320208352163864141 : Int) * 10000119126451609 * (131731105000000000 : Int) = (48440069450721288047 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082F00U / q11EdgeS000G004082Y) = N3.frac (48440069450721288047) (131731105000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082F00AtanArgument = N3.frac (48440069450721288047) (131731105000000000) := rfl
  have hInt10 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48440069450721288047 : Int) * 131731105000000000 = (48440069450721288047 : Int) * 131731105000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082F00U / q11EdgeS000G004082Y) = q11EdgeS000G004082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082F00LogK : Int := 3
def q11EdgeS000G004082F00LogDown : Rat := ((1160953216977 : Rat) / 1099511627776)
def q11EdgeS000G004082F00LogUp : Rat := ((580476608489 : Rat) / 549755813888)
def q11EdgeS000G004082F00LogY : Rat := ((61441589201 : Rat) / 2260464844753)
theorem q11EdgeS000G004082F00LogK_exact : logRed q11EdgeS000G004082F00LogArgument = q11EdgeS000G004082F00LogK := by
  have hBridge1 : q11EdgeS000G004082F00LogArgument = N3.frac (21118119133272536787352109862720705667881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-474185982301208443249786639106669285479 : Int) * 21118119133272536787352109862720705667881 + (4005470994148181024377196945097617991670 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082F00LogArgument.num = (21118119133272536787352109862720705667881 : Int) ∧ q11EdgeS000G004082F00LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-474185982301208443249786639106669285479) (4005470994148181024377196945097617991670) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 21118119133272536787352109862720705667881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21118119133272536787352109862720705667881 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21118119133272536787352109862720705667881 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20000476508644658294590283737776200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21118119133272536787352109862720705667881 : Int) * 1 * (20000476508644658294590283737776200000000 : Int) = (21118119133272536787352109862720705667881 : Int) * 2500059563580582286823785467222025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082F00LogArgument / pow2z (3 : Int)) = N3.frac (21118119133272536787352109862720705667881) (20000476508644658294590283737776200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20000476508644658294590283737776200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20000476508644658294590283737776199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (21118119133272536787352109862720705667881 : Int) * 3 ≤ (4 : Int) * 20000476508644658294590283737776200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16647548634761022816304805362942682996357 rfl
  have hBridge42 : (q11EdgeS000G004082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20000476508644658294590283737776200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20000476508644658294590283737776199999999 rfl
  have hInt45 : (2 : Int) * 20000476508644658294590283737776200000000 ≤ (21118119133272536787352109862720705667881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23353404382528293772875762112609717003643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G004082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21118119133272536787352109862720705667881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G004082F00LogDown_exact : rdn (q11EdgeS000G004082F00LogArgument / pow2z q11EdgeS000G004082F00LogK) = q11EdgeS000G004082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogArgument = N3.frac (21118119133272536787352109862720705667881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20000476508644658294590283737776200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21118119133272536787352109862720705667881 : Int) * 1 * (20000476508644658294590283737776200000000 : Int) = (21118119133272536787352109862720705667881 : Int) * 2500059563580582286823785467222025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F00LogArgument / pow2z q11EdgeS000G004082F00LogK) = N3.frac (21118119133272536787352109862720705667881) (20000476508644658294590283737776200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20000476508644658294590283737776200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160953216977 : Int) * 20000476508644658294590283737776200000000 ≤ (21118119133272536787352109862720705667881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8043807626863422489539698884680150662656 rfl
  have hInt18 : (21118119133272536787352109862720705667881 : Int) * 1099511627776 < ((1160953216977 : Int)+1) * 20000476508644658294590283737776200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11956668881781235805050584853096049337343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082F00LogArgument / pow2z q11EdgeS000G004082F00LogK)) = N3.frac (1160953216977) 1099511627776 := root129_rdn_cert (1160953216977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F00LogDown = N3.frac (1160953216977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160953216977 : Int) * 1099511627776 = (1160953216977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082F00LogArgument / pow2z q11EdgeS000G004082F00LogK)) = q11EdgeS000G004082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F00LogUp_exact : rup (q11EdgeS000G004082F00LogArgument / pow2z q11EdgeS000G004082F00LogK) = q11EdgeS000G004082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogArgument = N3.frac (21118119133272536787352109862720705667881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20000476508644658294590283737776200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21118119133272536787352109862720705667881 : Int) * 1 * (20000476508644658294590283737776200000000 : Int) = (21118119133272536787352109862720705667881 : Int) * 2500059563580582286823785467222025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F00LogArgument / pow2z q11EdgeS000G004082F00LogK) = N3.frac (21118119133272536787352109862720705667881) (20000476508644658294590283737776200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20000476508644658294590283737776200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160953216978 : Int)-1) * 20000476508644658294590283737776200000000 < (21118119133272536787352109862720705667881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8043807626863422489539698884680150662655 rfl
  have hInt18 : (21118119133272536787352109862720705667881 : Int) * 1099511627776 ≤ (1160953216978 : Int) * 20000476508644658294590283737776200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11956668881781235805050584853096049337344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082F00LogArgument / pow2z q11EdgeS000G004082F00LogK)) = N3.frac (1160953216978) 1099511627776 := root129_rup_cert (1160953216978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F00LogUp = N3.frac (580476608489) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160953216978 : Int) * 549755813888 = (580476608489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082F00LogArgument / pow2z q11EdgeS000G004082F00LogK)) = q11EdgeS000G004082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F00LogY_exact : logCoordinate q11EdgeS000G004082F00LogDown = q11EdgeS000G004082F00LogY := by
  have hBridge1 : q11EdgeS000G004082F00LogDown = N3.frac (1160953216977) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160953216977 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61441589201 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082F00LogDown - (1 : Rat)) = N3.frac (61441589201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160953216977 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260464844753 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082F00LogDown + (1 : Rat)) = N3.frac (2260464844753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61441589201 : Int) * 1099511627776 * (2260464844753 : Int) = (61441589201 : Int) * 1099511627776 * (2260464844753 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082F00LogDown - (1 : Rat)) / (q11EdgeS000G004082F00LogDown + (1 : Rat))) = N3.frac (61441589201) (2260464844753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082F00LogDown = ((q11EdgeS000G004082F00LogDown - (1 : Rat)) / (q11EdgeS000G004082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082F00LogDown = N3.frac (61441589201) (2260464844753) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt23 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61441589201 : Int) * 2260464844753 = (61441589201 : Int) * 2260464844753 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082F00LogDown = q11EdgeS000G004082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082F00LogH0 : Rat := ((12072238251450639658878723705835228544144053180989193970282223827798627976608054611111887677410146801479843851410932426952690412 : Rat) / 12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785)
def q11EdgeS000G004082F00LogH1 : Rat := ((787692328437481466899387707761327547753546364100027957924254701322505126633143800599805301621277993827 : Rat) / 2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865)
def q11EdgeS000G004082F00LogH2 : Rat := ((92501555028420430317545896877941205282130552142792032960968550625475215711072 : Rat) / 462263690334734924499313247535692634241166501747274330651015154915808701370985)
def q11EdgeS000G004082F00LogH3 : Rat := ((2586281892033229077642000799710081246421035242387375 : Rat) / 18093569932756587593775333557904051007313812778150133)
def q11EdgeS000G004082F00LogH4 : Rat := ((56240690077958148266306708 : Rat) / 505860430122056234771469891)
def q11EdgeS000G004082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F00LogP1 : Rat := ((3775068883544439818401 : Rat) / 5109701314364204391631009)
def q11EdgeS000G004082F00LogP2 : Rat := ((14251145075505463323519986548026513858196801 : Rat) / 26109047522015277913095719419774965378519210358081)
def q11EdgeS000G004082F00LogP3 : Rat := ((53799054329418250926032563131174064913348536015133059201759135201 : Rat) / 133409434440038939249441052679853574095574747979011350837233810942513333729)
def q11EdgeS000G004082F00LogP4 : Rat := ((203095135963103617932405469087372478465553125487678091646055981097942376071575246633601 : Rat) / 681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561)
def q11EdgeS000G004082F00LogP5 : Rat := ((766698128173539783103223221674223172368925482789958790468377608697803392751731130182728512392887515024692001 : Rat) / 3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049)
def q11EdgeS000G004082F00LogP6 : Rat := ((2894338246739696648826735782471438840253556217373409365575155720797904853441414651172594687366332729722778306278168355055397310401 : Rat) / 17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441)
theorem q11EdgeS000G004082F00LogH6_exact : hsum (q11EdgeS000G004082F00LogY ^ 2) 6 0 = q11EdgeS000G004082F00LogH6 := by
  have hBridge1 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt2 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge6 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge8 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082F00LogH5_exact : hsum (q11EdgeS000G004082F00LogY ^ 2) 5 1 = q11EdgeS000G004082F00LogH5 := by
  have hBridge1 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt2 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge6 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge8 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3775068883544439818401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109701314364204391631009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH6)) = q11EdgeS000G004082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 5 0 q11EdgeS000G004082F00LogH6 q11EdgeS000G004082F00LogH5 q11EdgeS000G004082F00LogH6_exact hBridge32
theorem q11EdgeS000G004082F00LogH4_exact : hsum (q11EdgeS000G004082F00LogY ^ 2) 4 2 = q11EdgeS000G004082F00LogH4 := by
  have hBridge1 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt2 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge6 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge8 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogH4 = N3.frac (56240690077958148266306708) (505860430122056234771469891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56206714458006248307941099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3775068883544439818401 : Int) * (1 : Int) * (56206714458006248307941099 : Int) = (3775068883544439818401 : Int) * 5109701314364204391631009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH5) = N3.frac (3775068883544439818401) (56206714458006248307941099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56206714458006248307941099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505860430122056234771469891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56206714458006248307941099 + (3775068883544439818401 : Int) * 9) * (505860430122056234771469891 : Int) = (56240690077958148266306708 : Int) * 9 * 56206714458006248307941099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH5)) = N3.frac (56240690077958148266306708) (505860430122056234771469891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505860430122056234771469891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505860430122056234771469891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56240690077958148266306708 : Int) * 505860430122056234771469891 = (56240690077958148266306708 : Int) * 505860430122056234771469891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH5)) = q11EdgeS000G004082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 4 1 q11EdgeS000G004082F00LogH5 q11EdgeS000G004082F00LogH4 q11EdgeS000G004082F00LogH5_exact hBridge32
theorem q11EdgeS000G004082F00LogH3_exact : hsum (q11EdgeS000G004082F00LogY ^ 2) 3 3 = q11EdgeS000G004082F00LogH3 := by
  have hBridge1 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt2 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge6 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge8 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogH3 = N3.frac (2586281892033229077642000799710081246421035242387375) (18093569932756587593775333557904051007313812778150133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F00LogH4 = N3.frac (56240690077958148266306708) (505860430122056234771469891) := rfl
  have hInt19 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505860430122056234771469891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2584795704679512513396476222557721572473401825450019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3775068883544439818401 : Int) * (56240690077958148266306708 : Int) * (2584795704679512513396476222557721572473401825450019 : Int) = (212312479102366320789225307479953421090488133908 : Int) * 5109701314364204391631009 * 505860430122056234771469891 := rfl
  have hBridge23 : ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH4) = N3.frac (212312479102366320789225307479953421090488133908) (2584795704679512513396476222557721572473401825450019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2584795704679512513396476222557721572473401825450019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18093569932756587593775333557904051007313812778150133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2584795704679512513396476222557721572473401825450019 + (212312479102366320789225307479953421090488133908 : Int) * 7) * (18093569932756587593775333557904051007313812778150133 : Int) = (2586281892033229077642000799710081246421035242387375 : Int) * 7 * 2584795704679512513396476222557721572473401825450019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH4)) = N3.frac (2586281892033229077642000799710081246421035242387375) (18093569932756587593775333557904051007313812778150133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18093569932756587593775333557904051007313812778150133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18093569932756587593775333557904051007313812778150133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2586281892033229077642000799710081246421035242387375 : Int) * 18093569932756587593775333557904051007313812778150133 = (2586281892033229077642000799710081246421035242387375 : Int) * 18093569932756587593775333557904051007313812778150133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH4)) = q11EdgeS000G004082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 3 2 q11EdgeS000G004082F00LogH4 q11EdgeS000G004082F00LogH3 q11EdgeS000G004082F00LogH4_exact hBridge32
theorem q11EdgeS000G004082F00LogH2_exact : hsum (q11EdgeS000G004082F00LogY ^ 2) 2 4 = q11EdgeS000G004082F00LogH2 := by
  have hBridge1 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt2 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge6 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge8 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogH2 = N3.frac (92501555028420430317545896877941205282130552142792032960968550625475215711072) (462263690334734924499313247535692634241166501747274330651015154915808701370985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F00LogH3 = N3.frac (2586281892033229077642000799710081246421035242387375) (18093569932756587593775333557904051007313812778150133) := rfl
  have hInt19 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18093569932756587593775333557904051007313812778150133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92452738066946984899862649507138526848233300349454866130203030983161740274197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3775068883544439818401 : Int) * (2586281892033229077642000799710081246421035242387375 : Int) * (92452738066946984899862649507138526848233300349454866130203030983161740274197 : Int) = (9763392294689083536649474160535686779450358667433366153103928462695087375 : Int) * 5109701314364204391631009 * 18093569932756587593775333557904051007313812778150133 := rfl
  have hBridge23 : ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH3) = N3.frac (9763392294689083536649474160535686779450358667433366153103928462695087375) (92452738066946984899862649507138526848233300349454866130203030983161740274197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92452738066946984899862649507138526848233300349454866130203030983161740274197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462263690334734924499313247535692634241166501747274330651015154915808701370985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92452738066946984899862649507138526848233300349454866130203030983161740274197 + (9763392294689083536649474160535686779450358667433366153103928462695087375 : Int) * 5) * (462263690334734924499313247535692634241166501747274330651015154915808701370985 : Int) = (92501555028420430317545896877941205282130552142792032960968550625475215711072 : Int) * 5 * 92452738066946984899862649507138526848233300349454866130203030983161740274197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH3)) = N3.frac (92501555028420430317545896877941205282130552142792032960968550625475215711072) (462263690334734924499313247535692634241166501747274330651015154915808701370985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462263690334734924499313247535692634241166501747274330651015154915808701370985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462263690334734924499313247535692634241166501747274330651015154915808701370985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92501555028420430317545896877941205282130552142792032960968550625475215711072 : Int) * 462263690334734924499313247535692634241166501747274330651015154915808701370985 = (92501555028420430317545896877941205282130552142792032960968550625475215711072 : Int) * 462263690334734924499313247535692634241166501747274330651015154915808701370985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH3)) = q11EdgeS000G004082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 2 3 q11EdgeS000G004082F00LogH3 q11EdgeS000G004082F00LogH2 q11EdgeS000G004082F00LogH3_exact hBridge32
theorem q11EdgeS000G004082F00LogH1_exact : hsum (q11EdgeS000G004082F00LogY ^ 2) 1 5 = q11EdgeS000G004082F00LogH1 := by
  have hBridge1 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt2 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge6 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge8 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogH1 = N3.frac (787692328437481466899387707761327547753546364100027957924254701322505126633143800599805301621277993827) (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F00LogH2 = N3.frac (92501555028420430317545896877941205282130552142792032960968550625475215711072) (462263690334734924499313247535692634241166501747274330651015154915808701370985) := rfl
  have hInt19 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462263690334734924499313247535692634241166501747274330651015154915808701370985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3775068883544439818401 : Int) * (92501555028420430317545896877941205282130552142792032960968550625475215711072 : Int) * (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 : Int) = (349199742067263676954720651704205656024295266004421396150258284854220997942186527178638341765035872 : Int) * 5109701314364204391631009 * 462263690334734924499313247535692634241166501747274330651015154915808701370985 := rfl
  have hBridge23 : ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH2) = N3.frac (349199742067263676954720651704205656024295266004421396150258284854220997942186527178638341765035872) (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 + (349199742067263676954720651704205656024295266004421396150258284854220997942186527178638341765035872 : Int) * 3) * (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 : Int) = (787692328437481466899387707761327547753546364100027957924254701322505126633143800599805301621277993827 : Int) * 3 * 2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH2)) = N3.frac (787692328437481466899387707761327547753546364100027957924254701322505126633143800599805301621277993827) (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (787692328437481466899387707761327547753546364100027957924254701322505126633143800599805301621277993827 : Int) * 2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 = (787692328437481466899387707761327547753546364100027957924254701322505126633143800599805301621277993827 : Int) * 2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH2)) = q11EdgeS000G004082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 1 4 q11EdgeS000G004082F00LogH2 q11EdgeS000G004082F00LogH1 q11EdgeS000G004082F00LogH2_exact hBridge32
theorem q11EdgeS000G004082F00LogH0_exact : hsum (q11EdgeS000G004082F00LogY ^ 2) 0 6 = q11EdgeS000G004082F00LogH0 := by
  have hBridge1 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt2 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge6 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge8 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F00LogH0 = N3.frac (12072238251450639658878723705835228544144053180989193970282223827798627976608054611111887677410146801479843851410932426952690412) (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F00LogH1 = N3.frac (787692328437481466899387707761327547753546364100027957924254701322505126633143800599805301621277993827) (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865) := rfl
  have hInt19 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3775068883544439818401 : Int) * (787692328437481466899387707761327547753546364100027957924254701322505126633143800599805301621277993827 : Int) * (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 : Int) = (2973592798891003364831436285242990952446778260361423281364240241140352149662050903787222049355192958479619407077709479010627 : Int) * 5109701314364204391631009 * 2362029386086242609667298961328870026292566206502070609584313329112952716905604842217879989838538873865 := rfl
  have hBridge23 : ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH1) = N3.frac (2973592798891003364831436285242990952446778260361423281364240241140352149662050903787222049355192958479619407077709479010627) (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 + (2973592798891003364831436285242990952446778260361423281364240241140352149662050903787222049355192958479619407077709479010627 : Int) * 1) * (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 : Int) = (12072238251450639658878723705835228544144053180989193970282223827798627976608054611111887677410146801479843851410932426952690412 : Int) * 1 * 12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH1)) = N3.frac (12072238251450639658878723705835228544144053180989193970282223827798627976608054611111887677410146801479843851410932426952690412) (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12072238251450639658878723705835228544144053180989193970282223827798627976608054611111887677410146801479843851410932426952690412 : Int) * 12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 = (12072238251450639658878723705835228544144053180989193970282223827798627976608054611111887677410146801479843851410932426952690412 : Int) * 12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F00LogY ^ 2) * q11EdgeS000G004082F00LogH1)) = q11EdgeS000G004082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 0 5 q11EdgeS000G004082F00LogH1 q11EdgeS000G004082F00LogH0 q11EdgeS000G004082F00LogH1_exact hBridge32
theorem q11EdgeS000G004082F00LogP0_exact : (q11EdgeS000G004082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F00LogP0 := by
  have hBridge1 : q11EdgeS000G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082F00LogP1_exact : (q11EdgeS000G004082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F00LogP1 := by
  have hBridge1 : q11EdgeS000G004082F00LogP1 = N3.frac (3775068883544439818401) (5109701314364204391631009) := rfl
  have hBridge2 : q11EdgeS000G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt4 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge8 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge10 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3775068883544439818401 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 1 * 5109701314364204391631009 := rfl
  have hBridge15 : (q11EdgeS000G004082F00LogP0 * (q11EdgeS000G004082F00LogY ^ 2)) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3775068883544439818401 : Int) * 5109701314364204391631009 = (3775068883544439818401 : Int) * 5109701314364204391631009 := rfl
  have hBridge19 : (q11EdgeS000G004082F00LogP0 * (q11EdgeS000G004082F00LogY ^ 2)) = q11EdgeS000G004082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 0 q11EdgeS000G004082F00LogP0 q11EdgeS000G004082F00LogP1 q11EdgeS000G004082F00LogP0_exact hBridge19
theorem q11EdgeS000G004082F00LogP2_exact : (q11EdgeS000G004082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F00LogP2 := by
  have hBridge1 : q11EdgeS000G004082F00LogP2 = N3.frac (14251145075505463323519986548026513858196801) (26109047522015277913095719419774965378519210358081) := rfl
  have hBridge2 : q11EdgeS000G004082F00LogP1 = N3.frac (3775068883544439818401) (5109701314364204391631009) := rfl
  have hBridge3 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt4 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge8 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge10 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge9.trans hBridge8
  have hInt11 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26109047522015277913095719419774965378519210358081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3775068883544439818401 : Int) * (3775068883544439818401 : Int) * (26109047522015277913095719419774965378519210358081 : Int) = (14251145075505463323519986548026513858196801 : Int) * 5109701314364204391631009 * 5109701314364204391631009 := rfl
  have hBridge15 : (q11EdgeS000G004082F00LogP1 * (q11EdgeS000G004082F00LogY ^ 2)) = N3.frac (14251145075505463323519986548026513858196801) (26109047522015277913095719419774965378519210358081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26109047522015277913095719419774965378519210358081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26109047522015277913095719419774965378519210358081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14251145075505463323519986548026513858196801 : Int) * 26109047522015277913095719419774965378519210358081 = (14251145075505463323519986548026513858196801 : Int) * 26109047522015277913095719419774965378519210358081 := rfl
  have hBridge19 : (q11EdgeS000G004082F00LogP1 * (q11EdgeS000G004082F00LogY ^ 2)) = q11EdgeS000G004082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 1 q11EdgeS000G004082F00LogP1 q11EdgeS000G004082F00LogP2 q11EdgeS000G004082F00LogP1_exact hBridge19
theorem q11EdgeS000G004082F00LogP3_exact : (q11EdgeS000G004082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F00LogP3 := by
  have hBridge1 : q11EdgeS000G004082F00LogP3 = N3.frac (53799054329418250926032563131174064913348536015133059201759135201) (133409434440038939249441052679853574095574747979011350837233810942513333729) := rfl
  have hBridge2 : q11EdgeS000G004082F00LogP2 = N3.frac (14251145075505463323519986548026513858196801) (26109047522015277913095719419774965378519210358081) := rfl
  have hBridge3 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt4 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge8 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge10 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge9.trans hBridge8
  have hInt11 : (26109047522015277913095719419774965378519210358081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133409434440038939249441052679853574095574747979011350837233810942513333729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14251145075505463323519986548026513858196801 : Int) * (3775068883544439818401 : Int) * (133409434440038939249441052679853574095574747979011350837233810942513333729 : Int) = (53799054329418250926032563131174064913348536015133059201759135201 : Int) * 26109047522015277913095719419774965378519210358081 * 5109701314364204391631009 := rfl
  have hBridge15 : (q11EdgeS000G004082F00LogP2 * (q11EdgeS000G004082F00LogY ^ 2)) = N3.frac (53799054329418250926032563131174064913348536015133059201759135201) (133409434440038939249441052679853574095574747979011350837233810942513333729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133409434440038939249441052679853574095574747979011350837233810942513333729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133409434440038939249441052679853574095574747979011350837233810942513333729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53799054329418250926032563131174064913348536015133059201759135201 : Int) * 133409434440038939249441052679853574095574747979011350837233810942513333729 = (53799054329418250926032563131174064913348536015133059201759135201 : Int) * 133409434440038939249441052679853574095574747979011350837233810942513333729 := rfl
  have hBridge19 : (q11EdgeS000G004082F00LogP2 * (q11EdgeS000G004082F00LogY ^ 2)) = q11EdgeS000G004082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 2 q11EdgeS000G004082F00LogP2 q11EdgeS000G004082F00LogP3 q11EdgeS000G004082F00LogP2_exact hBridge19
theorem q11EdgeS000G004082F00LogP4_exact : (q11EdgeS000G004082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F00LogP4 := by
  have hBridge1 : q11EdgeS000G004082F00LogP4 = N3.frac (203095135963103617932405469087372478465553125487678091646055981097942376071575246633601) (681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561) := rfl
  have hBridge2 : q11EdgeS000G004082F00LogP3 = N3.frac (53799054329418250926032563131174064913348536015133059201759135201) (133409434440038939249441052679853574095574747979011350837233810942513333729) := rfl
  have hBridge3 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt4 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge8 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge10 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge9.trans hBridge8
  have hInt11 : (133409434440038939249441052679853574095574747979011350837233810942513333729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53799054329418250926032563131174064913348536015133059201759135201 : Int) * (3775068883544439818401 : Int) * (681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561 : Int) = (203095135963103617932405469087372478465553125487678091646055981097942376071575246633601 : Int) * 133409434440038939249441052679853574095574747979011350837233810942513333729 * 5109701314364204391631009 := rfl
  have hBridge15 : (q11EdgeS000G004082F00LogP3 * (q11EdgeS000G004082F00LogY ^ 2)) = N3.frac (203095135963103617932405469087372478465553125487678091646055981097942376071575246633601) (681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203095135963103617932405469087372478465553125487678091646055981097942376071575246633601 : Int) * 681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561 = (203095135963103617932405469087372478465553125487678091646055981097942376071575246633601 : Int) * 681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561 := rfl
  have hBridge19 : (q11EdgeS000G004082F00LogP3 * (q11EdgeS000G004082F00LogY ^ 2)) = q11EdgeS000G004082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 3 q11EdgeS000G004082F00LogP3 q11EdgeS000G004082F00LogP4 q11EdgeS000G004082F00LogP3_exact hBridge19
theorem q11EdgeS000G004082F00LogP5_exact : (q11EdgeS000G004082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F00LogP5 := by
  have hBridge1 : q11EdgeS000G004082F00LogP5 = N3.frac (766698128173539783103223221674223172368925482789958790468377608697803392751731130182728512392887515024692001) (3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049) := rfl
  have hBridge2 : q11EdgeS000G004082F00LogP4 = N3.frac (203095135963103617932405469087372478465553125487678091646055981097942376071575246633601) (681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561) := rfl
  have hBridge3 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt4 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge8 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge10 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge9.trans hBridge8
  have hInt11 : (681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203095135963103617932405469087372478465553125487678091646055981097942376071575246633601 : Int) * (3775068883544439818401 : Int) * (3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049 : Int) = (766698128173539783103223221674223172368925482789958790468377608697803392751731130182728512392887515024692001 : Int) * 681682362506852124002106482345994235582270189466687044613077439859438013536971094435174600242002561 * 5109701314364204391631009 := rfl
  have hBridge15 : (q11EdgeS000G004082F00LogP4 * (q11EdgeS000G004082F00LogY ^ 2)) = N3.frac (766698128173539783103223221674223172368925482789958790468377608697803392751731130182728512392887515024692001) (3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (766698128173539783103223221674223172368925482789958790468377608697803392751731130182728512392887515024692001 : Int) * 3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049 = (766698128173539783103223221674223172368925482789958790468377608697803392751731130182728512392887515024692001 : Int) * 3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049 := rfl
  have hBridge19 : (q11EdgeS000G004082F00LogP4 * (q11EdgeS000G004082F00LogY ^ 2)) = q11EdgeS000G004082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 4 q11EdgeS000G004082F00LogP4 q11EdgeS000G004082F00LogP5 q11EdgeS000G004082F00LogP4_exact hBridge19
theorem q11EdgeS000G004082F00LogP6_exact : (q11EdgeS000G004082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F00LogP6 := by
  have hBridge1 : q11EdgeS000G004082F00LogP6 = N3.frac (2894338246739696648826735782471438840253556217373409365575155720797904853441414651172594687366332729722778306278168355055397310401) (17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441) := rfl
  have hBridge2 : q11EdgeS000G004082F00LogP5 = N3.frac (766698128173539783103223221674223172368925482789958790468377608697803392751731130182728512392887515024692001) (3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049) := rfl
  have hBridge3 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hInt4 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge8 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge10 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge9.trans hBridge8
  have hInt11 : (3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (766698128173539783103223221674223172368925482789958790468377608697803392751731130182728512392887515024692001 : Int) * (3775068883544439818401 : Int) * (17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441 : Int) = (2894338246739696648826735782471438840253556217373409365575155720797904853441414651172594687366332729722778306278168355055397310401 : Int) * 3483193263680158342139651448643574474225571833399374472438920515889606818025510118386176177593302051521317238673551145014049 * 5109701314364204391631009 := rfl
  have hBridge15 : (q11EdgeS000G004082F00LogP5 * (q11EdgeS000G004082F00LogY ^ 2)) = N3.frac (2894338246739696648826735782471438840253556217373409365575155720797904853441414651172594687366332729722778306278168355055397310401) (17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2894338246739696648826735782471438840253556217373409365575155720797904853441414651172594687366332729722778306278168355055397310401 : Int) * 17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441 = (2894338246739696648826735782471438840253556217373409365575155720797904853441414651172594687366332729722778306278168355055397310401 : Int) * 17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441 := rfl
  have hBridge19 : (q11EdgeS000G004082F00LogP5 * (q11EdgeS000G004082F00LogY ^ 2)) = q11EdgeS000G004082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00LogY ^ 2) 5 q11EdgeS000G004082F00LogP5 q11EdgeS000G004082F00LogP6 q11EdgeS000G004082F00LogP5_exact hBridge19
def q11EdgeS000G004082F00LogPositive : QI := ⟨((2346156428949 : Rat) / 1099511627776), ((2346156428951 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F00LogPositive_exact : logPos q11EdgeS000G004082F00LogArgument q11EdgeS000G004082F00LogK = q11EdgeS000G004082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082F00LogArgument q11EdgeS000G004082F00LogK q11EdgeS000G004082F00LogDown q11EdgeS000G004082F00LogUp q11EdgeS000G004082F00LogY q11EdgeS000G004082F00LogH0 q11EdgeS000G004082F00LogP6 q11EdgeS000G004082F00LogPositive
    q11EdgeS000G004082F00LogDown_exact q11EdgeS000G004082F00LogUp_exact q11EdgeS000G004082F00LogY_exact q11EdgeS000G004082F00LogH0_exact q11EdgeS000G004082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F00LogDown = N3.frac (1160953216977) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082F00LogUp = N3.frac (580476608489) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082F00LogY = N3.frac (61441589201) (2260464844753) := rfl
  have hBridge7 : q11EdgeS000G004082F00LogH0 = N3.frac (12072238251450639658878723705835228544144053180989193970282223827798627976608054611111887677410146801479843851410932426952690412) (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785) := rfl
  have hBridge8 : q11EdgeS000G004082F00LogP6 = N3.frac (2894338246739696648826735782471438840253556217373409365575155720797904853441414651172594687366332729722778306278168355055397310401) (17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160953216977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160953216976 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260464844753 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260464844752 rfl
  have hInt15 : (0 : Int) * 2260464844753 ≤ (61441589201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61441589201 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G004082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61441589201 : Int) * (12072238251450639658878723705835228544144053180989193970282223827798627976608054611111887677410146801479843851410932426952690412 : Int) * (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 : Int) = (741737503382228744249505314213108478803248209713435358742186598460337064290177928803710412523088247365628664800016194417197144555835440812 : Int) * 2260464844753 * 12069264658651748655513892269549985553191606402728832547000859587557487624458392560208100455360791608521364232003854717473679785 := rfl
  have hBridge21 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0) = N3.frac (741737503382228744249505314213108478803248209713435358742186598460337064290177928803710412523088247365628664800016194417197144555835440812) (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (741737503382228744249505314213108478803248209713435358742186598460337064290177928803710412523088247365628664800016194417197144555835440812 : Int) * (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 : Int) = (1483475006764457488499010628426216957606496419426870717484373196920674128580355857607420825046176494731257329600032388834394289111670881624 : Int) * 1 * 27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) = N3.frac (1483475006764457488499010628426216957606496419426870717484373196920674128580355857607420825046176494731257329600032388834394289111670881624) (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40231927809399766558328730801473442719490436601916183943404881306212808659237398962154506249467431417586043205629832982403243009478979085778577621409315747421073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61441589201 : Int) * (2894338246739696648826735782471438840253556217373409365575155720797904853441414651172594687366332729722778306278168355055397310401 : Int) * (40231927809399766558328730801473442719490436601916183943404881306212808659237398962154506249467431417586043205629832982403243009478979085778577621409315747421073 : Int) = (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601 : Int) * 2260464844753 * 17798077197611047840090899364540170436727963667927775700215785441319751054674498807637553617850627162129189456461439805381807935795739236953329045441 := rfl
  have hBridge31 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) = N3.frac (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601) (40231927809399766558328730801473442719490436601916183943404881306212808659237398962154506249467431417586043205629832982403243009478979085778577621409315747421073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260464844753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61441589201 : Int) * (61441589201 : Int) * (5109701314364204391631009 : Int) = (3775068883544439818401 : Int) * 2260464844753 * 2260464844753 := rfl
  have hBridge36 : (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) = N3.frac (3775068883544439818401) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G004082F00LogY ^ 2) = (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogY) := pow_two q11EdgeS000G004082F00LogY
  have hBridge38 : (q11EdgeS000G004082F00LogY ^ 2) = N3.frac (3775068883544439818401) (5109701314364204391631009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109701314364204391631009 - (3775068883544439818401 : Int) * 1) * (5109701314364204391631009 : Int) = (5105926245480659951812608 : Int) * 1 * 5109701314364204391631009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2)) = N3.frac (5105926245480659951812608) (5109701314364204391631009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40231927809399766558328730801473442719490436601916183943404881306212808659237398962154506249467431417586043205629832982403243009478979085778577621409315747421073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109701314364204391631009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40202204291437705529464495168519320539856964155216992677339430279570849818650980697961965818689997520768530360097781139572098057770739259379342641817800855781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105926245480659951812608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601 : Int) * 5109701314364204391631009 * (40202204291437705529464495168519320539856964155216992677339430279570849818650980697961965818689997520768530360097781139572098057770739259379342641817800855781376 : Int) = (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601 : Int) * 40231927809399766558328730801473442719490436601916183943404881306212808659237398962154506249467431417586043205629832982403243009478979085778577621409315747421073 * (5105926245480659951812608 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))) = N3.frac (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601) (40202204291437705529464495168519320539856964155216992677339430279570849818650980697961965818689997520768530360097781139572098057770739259379342641817800855781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40202204291437705529464495168519320539856964155216992677339430279570849818650980697961965818689997520768530360097781139572098057770739259379342641817800855781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601 : Int) * (20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688 : Int) = (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601 : Int) * 1 * 40202204291437705529464495168519320539856964155216992677339430279570849818650980697961965818689997520768530360097781139572098057770739259379342641817800855781376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2)))) = N3.frac (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601) (20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G004082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G004082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G004082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G004082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((580476608489 : Int) * 1099511627776 - (1160953216977 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G004082F00LogUp - q11EdgeS000G004082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160953216977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160953216977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160953216977 : Int) = (1 : Int) * 1099511627776 * (1160953216977 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G004082F00LogUp - q11EdgeS000G004082F00LogDown) / q11EdgeS000G004082F00LogDown) = N3.frac (1) (1160953216977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1483475006764457488499010628426216957606496419426870717484373196920674128580355857607420825046176494731257329600032388834394289111670881624 : Int) * 20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688 - (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601 : Int) * 27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105) * (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) = (1262418995258873841291352598071802911788078387541048389851571707838902875250166611221843507771706869996141221455915324635661489254146884206750939695255083833680077 : Int) * 27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 * 20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) = N3.frac (1262418995258873841291352598071802911788078387541048389851571707838902875250166611221843507771706869996141221455915324635661489254146884206750939695255083833680077) (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G004082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1262418995258873841291352598071802911788078387541048389851571707838902875250166611221843507771706869996141221455915324635661489254146884206750939695255083833680077 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640) * (2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 : Int) = (4724535101899790835041376440542132896847288471429187755040141496343049397278218478929341780616921664864303495117892387386413093862470436417751449108225744887813688681823800681789 : Int) * 23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) + ((q11EdgeS000G004082F00LogK : Rat) * L2.lo)) = N3.frac (4724535101899790835041376440542132896847288471429187755040141496343049397278218478929341780616921664864303495117892387386413093862470436417751449108225744887813688681823800681789) (2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1483475006764457488499010628426216957606496419426870717484373196920674128580355857607420825046176494731257329600032388834394289111670881624 : Int) * 20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688 + (177832741564923019076568658572377441738254863787216477460474748888869921946631510117649275730437240177507907306737779306031633143498526579601 : Int) * 27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105) * (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) = (1262418995258873841702146231086775085854951988843240280266940443187372938183863281155133027468425658367911048393225349445704755132711154403684012256736680232558387 : Int) * 27282148462902094562878186966523074922668657390807111258913231643345687873484059104318734001200160409959430750580360528031708251563659418105 * 20101102145718852764732247584259660269928482077608496338669715139785424909325490348980982909344998760384265180048890569786049028885369629689671320908900427890688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) = N3.frac (1262418995258873841702146231086775085854951988843240280266940443187372938183863281155133027468425658367911048393225349445704755132711154403684012256736680232558387) (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160953216977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1262418995258873841702146231086775085854951988843240280266940443187372938183863281155133027468425658367911048393225349445704755132711154403684012256736680232558387 : Int) * 1160953216977 + (1 : Int) * 23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640) * (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) = (1262418995278871868012594216647941802211728957994765760806715629773188954125809660323429615317877180910038478999856552903500062906626542681696472299461947909414707 : Int) * 23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 * 1160953216977 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) + ((q11EdgeS000G004082F00LogUp - q11EdgeS000G004082F00LogDown) / q11EdgeS000G004082F00LogDown)) = N3.frac (1262418995278871868012594216647941802211728957994765760806715629773188954125809660323429615317877180910038478999856552903500062906626542681696472299461947909414707) (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G004082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1262418995278871868012594216647941802211728957994765760806715629773188954125809660323429615317877180910038478999856552903500062906626542681696472299461947909414707 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640) * (2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 : Int) = (4724535101901697995494304214734089866609465729761743248756423970129708592099493580787570712507121625093520677594395916837074758110111910597901880978618989616150913749625213262531 : Int) * 23216772978305274943265745959819907611767396799637813271163520986452165770270941353073035260293473568243826282956468608102886628362601922291570375649779994213744640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) + ((q11EdgeS000G004082F00LogUp - q11EdgeS000G004082F00LogDown) / q11EdgeS000G004082F00LogDown)) + ((q11EdgeS000G004082F00LogK : Rat) * L2.hi)) = N3.frac (4724535101901697995494304214734089866609465729761743248756423970129708592099493580787570712507121625093520677594395916837074758110111910597901880978618989616150913749625213262531) (2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346156428949 : Int) * 2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 ≤ (4724535101899790835041376440542132896847288471429187755040141496343049397278218478929341780616921664864303495117892387386413093862470436417751449108225744887813688681823800681789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129371003019752156073259795532183892710489883136598623079806771857426847147267052689062960801559564456456922119966852471744248362886527602381237336214521230994832052801989771264 rfl
  have hInt114 : (4724535101899790835041376440542132896847288471429187755040141496343049397278218478929341780616921664864303495117892387386413093862470436417751449108225744887813688681823800681789 : Int) * 1099511627776 < ((2346156428949 : Int)+1) * 2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2084753006904685838241481907484088424390740432990969933816738732374232638695527494684998171657458529438866476752071856034161535134218300497019318813247224433005167947198010228735 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) + ((q11EdgeS000G004082F00LogK : Rat) * L2.lo))) = N3.frac (2346156428949) 1099511627776 := root129_rdn_cert (2346156428949 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346156428951 : Int)-1) * 2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 < (4724535101901697995494304214734089866609465729761743248756423970129708592099493580787570712507121625093520677594395916837074758110111910597901880978618989616150913749625213262531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12192087123944588517689002675840482686209996850112334772963118523464001345967788366596602099587849529952062554089681131298109531258113868445453675146023720197944216603439661055 rfl
  have hInt118 : (4724535101901697995494304214734089866609465729761743248756423970129708592099493580787570712507121625093520677594395916837074758110111910597901880978618989616150913749625213262531 : Int) * 1099511627776 ≤ (2346156428951 : Int) * 2214124009924437994314741703016272317101230316127568556896545504231659485842794547374061132459018093895323398872038708505905783497104828099400556149461745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2201931922800493405797052700340431834415020319277456222123582385708195484496826759007464530359430244365371336317949027374607673965846714230955102474315721943802055783396560338944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) + ((q11EdgeS000G004082F00LogUp - q11EdgeS000G004082F00LogDown) / q11EdgeS000G004082F00LogDown)) + ((q11EdgeS000G004082F00LogK : Rat) * L2.hi))) = N3.frac (2346156428951) 1099511627776 := root129_rup_cert (2346156428951 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G004082F00LogPositive.lo = N3.frac (2346156428949) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G004082F00LogPositive.hi = N3.frac (2346156428951) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346156428949 : Int) * 1099511627776 = (2346156428949 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) + ((q11EdgeS000G004082F00LogK : Rat) * L2.lo))) = q11EdgeS000G004082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346156428951 : Int) * 1099511627776 = (2346156428951 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F00LogY * q11EdgeS000G004082F00LogP6) / ((1 : Rat) - (q11EdgeS000G004082F00LogY ^ 2))))) + ((q11EdgeS000G004082F00LogUp - q11EdgeS000G004082F00LogDown) / q11EdgeS000G004082F00LogDown)) + ((q11EdgeS000G004082F00LogK : Rat) * L2.hi))) = q11EdgeS000G004082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G004082F00LogValue : QI := ⟨((2346156428949 : Rat) / 1099511627776), ((2346156428951 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F00LogValue_exact : logI q11EdgeS000G004082F00LogArgument = q11EdgeS000G004082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082F00LogArgument q11EdgeS000G004082F00LogK q11EdgeS000G004082F00LogPositive q11EdgeS000G004082F00LogValue q11EdgeS000G004082F00LogK_exact q11EdgeS000G004082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F00LogArgument = N3.frac (21118119133272536787352109862720705667881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (21118119133272536787352109862720705667881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21118119133272536787352109862720705667880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F00LogPositive.lo = N3.frac (2346156428949) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G004082F00LogPositive.hi = N3.frac (2346156428951) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082F00LogValue.lo = N3.frac (2346156428949) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G004082F00LogValue.hi = N3.frac (2346156428951) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2346156428949 : Int) * 1099511627776 = (2346156428949 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G004082F00LogPositive.lo = q11EdgeS000G004082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2346156428951 : Int) * 1099511627776 = (2346156428951 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082F00LogPositive.hi = q11EdgeS000G004082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082F00AtanMagnitude : Rat := ((48440069450721288047 : Rat) / 131731105000000000)
def q11EdgeS000G004082F00AtanReduced : Rat := ((131731105000000000 : Rat) / 48440069450721288047)
def q11EdgeS000G004082F00AtanRatio : Rat := ((131731105000000000 : Rat) / 48440069450721288047)
def q11EdgeS000G004082F00AtanDown : Rat := ((373760513 : Rat) / 137438953472)
def q11EdgeS000G004082F00AtanUp : Rat := ((2990084105 : Rat) / 1099511627776)
def q11EdgeS000G004082F00AtanIndex : Nat := 0
theorem q11EdgeS000G004082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082F00AtanArgument = q11EdgeS000G004082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082F00AtanArgument = N3.frac (48440069450721288047) (131731105000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt5 : (0 : Int) * 131731105000000000 ≤ (48440069450721288047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48440069450721288047 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082F00AtanMagnitude = N3.frac (48440069450721288047) (131731105000000000) := rfl
  have hInt8 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48440069450721288047 : Int) * 131731105000000000 = (48440069450721288047 : Int) * 131731105000000000 := rfl
  have hBridge11 : q11EdgeS000G004082F00AtanArgument = q11EdgeS000G004082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082F00AtanMagnitude = q11EdgeS000G004082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G004082F00AtanMagnitude = N3.frac (48440069450721288047) (131731105000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt5 : (1 : Int) * 131731105000000000 < (48440069450721288047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48308338345721288046 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131731105000000000 * (48440069450721288047 : Int) = (131731105000000000 : Int) * 1 * (48440069450721288047 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082F00AtanMagnitude) = N3.frac (131731105000000000) (48440069450721288047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082F00AtanReduced = N3.frac (131731105000000000) (48440069450721288047) := rfl
  have hInt14 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131731105000000000 : Int) * 48440069450721288047 = (131731105000000000 : Int) * 48440069450721288047 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082F00AtanMagnitude) = q11EdgeS000G004082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082F00AtanIndex_exact : atIdx q11EdgeS000G004082F00AtanReduced = q11EdgeS000G004082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G004082F00AtanReduced = N3.frac (131731105000000000) (48440069450721288047) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (48440069450721288047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48440069450721288046 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (131731105000000000 : Int) * 8 < (1 : Int) * 48440069450721288047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47386220610721288046 rfl
  have hBridge13 : q11EdgeS000G004082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082F00AtanIndex]
theorem q11EdgeS000G004082F00AtanRatio_exact : (q11EdgeS000G004082F00AtanReduced - (q11EdgeS000G004082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082F00AtanReduced * ((q11EdgeS000G004082F00AtanIndex : Rat) / 4)) = q11EdgeS000G004082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G004082F00AtanReduced = N3.frac (131731105000000000) (48440069450721288047) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131731105000000000 : Int) * 1 - (0 : Int) * 48440069450721288047) * (48440069450721288047 : Int) = (131731105000000000 : Int) * 48440069450721288047 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082F00AtanReduced - ((q11EdgeS000G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (131731105000000000) (48440069450721288047) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131731105000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 48440069450721288047 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082F00AtanReduced * ((q11EdgeS000G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082F00AtanReduced * ((q11EdgeS000G004082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (131731105000000000 : Int) * 1 * (48440069450721288047 : Int) = (131731105000000000 : Int) * 48440069450721288047 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F00AtanReduced - ((q11EdgeS000G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F00AtanReduced * ((q11EdgeS000G004082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (131731105000000000) (48440069450721288047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082F00AtanRatio = N3.frac (131731105000000000) (48440069450721288047) := rfl
  have hInt35 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48440069450721288047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (131731105000000000 : Int) * 48440069450721288047 = (131731105000000000 : Int) * 48440069450721288047 := rfl
  have hBridge38 : ((q11EdgeS000G004082F00AtanReduced - ((q11EdgeS000G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F00AtanReduced * ((q11EdgeS000G004082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082F00AtanDown_exact : rdn q11EdgeS000G004082F00AtanRatio = q11EdgeS000G004082F00AtanDown := by
  have hBridge1 : q11EdgeS000G004082F00AtanRatio = N3.frac (131731105000000000) (48440069450721288047) := rfl
  have hInt2 : 0 < (48440069450721288047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2990084104 : Int) * 48440069450721288047 ≤ (131731105000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26023437756260095112 rfl
  have hInt4 : (131731105000000000 : Int) * 1099511627776 < ((2990084104 : Int)+1) * 48440069450721288047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22416631694461192934 rfl
  have hBridge5 : (rdn q11EdgeS000G004082F00AtanRatio) = N3.frac (2990084104) 1099511627776 := root129_rdn_cert (2990084104 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2990084104 : Int) * 137438953472 = (373760513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082F00AtanRatio) = q11EdgeS000G004082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082F00AtanUp_exact : rup q11EdgeS000G004082F00AtanRatio = q11EdgeS000G004082F00AtanUp := by
  have hBridge1 : q11EdgeS000G004082F00AtanRatio = N3.frac (131731105000000000) (48440069450721288047) := rfl
  have hInt2 : 0 < (48440069450721288047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2990084105 : Int)-1) * 48440069450721288047 < (131731105000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26023437756260095111 rfl
  have hInt4 : (131731105000000000 : Int) * 1099511627776 ≤ (2990084105 : Int) * 48440069450721288047 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22416631694461192935 rfl
  have hBridge5 : (rup q11EdgeS000G004082F00AtanRatio) = N3.frac (2990084105) 1099511627776 := root129_rup_cert (2990084105 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F00AtanUp = N3.frac (2990084105) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2990084105 : Int) * 1099511627776 = (2990084105 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082F00AtanRatio) = q11EdgeS000G004082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082F00AtanH0 : Rat := ((1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051 : Rat) / (495 * 2 ^ 370))
def q11EdgeS000G004082F00AtanH1 : Rat := ((21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141 : Rat) / (495 * 2 ^ 296))
def q11EdgeS000G004082F00AtanH2 : Rat := ((667255155241410060749615806230928542200517659333319228285557299618771 : Rat) / (495 * 2 ^ 222))
def q11EdgeS000G004082F00AtanH3 : Rat := ((35324177208084145976644284396843461911033772095 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G004082F00AtanH4 : Rat := ((207782867973974687194103 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G004082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F00AtanP1 : Rat := ((139696921078023169 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G004082F00AtanP2 : Rat := ((19515229758679433958012912900802561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G004082F00AtanP3 : Rat := ((2726217511417730019492521903013676608056279452535809 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G004082F00AtanP4 : Rat := ((380844192534047358156480271283309573710223733536540012780517904158721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G004082F00AtanP5 : Rat := ((53202761107452274399397045374969654788644311545089824168271429088782927341742691406849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G004082F00AtanP6 : Rat := ((7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G004082F00AtanH6_exact : hsum (-q11EdgeS000G004082F00AtanDown ^ 2) 6 0 = q11EdgeS000G004082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge8 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (-139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082F00AtanH5_exact : hsum (-q11EdgeS000G004082F00AtanDown ^ 2) 5 1 = q11EdgeS000G004082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge8 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (-139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-139696921078023169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH6)) = q11EdgeS000G004082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F00AtanDown ^ 2) 5 0 q11EdgeS000G004082F00AtanH6 q11EdgeS000G004082F00AtanH5 q11EdgeS000G004082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43b0e72b9dcc5f10 : q11EdgeS000G004082F00AtanH4 = N3.frac (207782867973974687194103) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanH4_exact : hsum (-q11EdgeS000G004082F00AtanDown ^ 2) 4 2 = q11EdgeS000G004082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge8 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (-139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F00AtanH4 = N3.frac (207782867973974687194103) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_43b0e72b9dcc5f10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-139696921078023169 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-139696921078023169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH5) = N3.frac (-139696921078023169) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-139696921078023169 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207782867973974687194103 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH5)) = N3.frac (207782867973974687194103) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207782867973974687194103 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207782867973974687194103 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH5)) = q11EdgeS000G004082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F00AtanDown ^ 2) 4 1 q11EdgeS000G004082F00AtanH5 q11EdgeS000G004082F00AtanH4 q11EdgeS000G004082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_561a8f455f36b423 : q11EdgeS000G004082F00AtanH3 = N3.frac (35324177208084145976644284396843461911033772095) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanH3_exact : hsum (-q11EdgeS000G004082F00AtanDown ^ 2) 3 3 = q11EdgeS000G004082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge8 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (-139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F00AtanH3 = N3.frac (35324177208084145976644284396843461911033772095) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_561a8f455f36b423
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F00AtanH4 = N3.frac (207782867973974687194103) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_43b0e72b9dcc5f10
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-139696921078023169 : Int) * (207782867973974687194103 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-29026626908725649756192433077530634172407 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH4) = N3.frac (-29026626908725649756192433077530634172407) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-29026626908725649756192433077530634172407 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324177208084145976644284396843461911033772095 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH4)) = N3.frac (35324177208084145976644284396843461911033772095) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324177208084145976644284396843461911033772095 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324177208084145976644284396843461911033772095 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH4)) = q11EdgeS000G004082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F00AtanDown ^ 2) 3 2 q11EdgeS000G004082F00AtanH4 q11EdgeS000G004082F00AtanH3 q11EdgeS000G004082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_60829615e71ea32b : q11EdgeS000G004082F00AtanH2 = N3.frac (667255155241410060749615806230928542200517659333319228285557299618771) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanH2_exact : hsum (-q11EdgeS000G004082F00AtanDown ^ 2) 2 4 = q11EdgeS000G004082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge8 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (-139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F00AtanH2 = N3.frac (667255155241410060749615806230928542200517659333319228285557299618771) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_60829615e71ea32b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F00AtanH3 = N3.frac (35324177208084145976644284396843461911033772095) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_561a8f455f36b423
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-139696921078023169 : Int) * (35324177208084145976644284396843461911033772095 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-704954113654833678563434561463394400333024911988124351410809865 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH3) = N3.frac (-704954113654833678563434561463394400333024911988124351410809865) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-704954113654833678563434561463394400333024911988124351410809865 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (667255155241410060749615806230928542200517659333319228285557299618771 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH3)) = N3.frac (667255155241410060749615806230928542200517659333319228285557299618771) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (667255155241410060749615806230928542200517659333319228285557299618771 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (667255155241410060749615806230928542200517659333319228285557299618771 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH3)) = q11EdgeS000G004082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F00AtanDown ^ 2) 2 3 q11EdgeS000G004082F00AtanH3 q11EdgeS000G004082F00AtanH2 q11EdgeS000G004082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_beecf77382ec26ba : q11EdgeS000G004082F00AtanH1 = N3.frac (21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanH1_exact : hsum (-q11EdgeS000G004082F00AtanDown ^ 2) 1 5 = q11EdgeS000G004082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge8 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (-139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F00AtanH1 = N3.frac (21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_beecf77382ec26ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F00AtanH2 = N3.frac (667255155241410060749615806230928542200517659333319228285557299618771) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_60829615e71ea32b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-139696921078023169 : Int) * (667255155241410060749615806230928542200517659333319228285557299618771 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-93213490760663358928666053031560873051057872290026230123236457005290399951430005305299 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH2) = N3.frac (-93213490760663358928666053031560873051057872290026230123236457005290399951430005305299) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-93213490760663358928666053031560873051057872290026230123236457005290399951430005305299 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH2)) = N3.frac (21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH2)) = q11EdgeS000G004082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F00AtanDown ^ 2) 1 4 q11EdgeS000G004082F00AtanH2 q11EdgeS000G004082F00AtanH1 q11EdgeS000G004082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_42ec70681463758f : q11EdgeS000G004082F00AtanH0 = N3.frac (1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanH0_exact : hsum (-q11EdgeS000G004082F00AtanDown ^ 2) 0 6 = q11EdgeS000G004082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge8 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (-139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F00AtanH0 = N3.frac (1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_42ec70681463758f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F00AtanH1 = N3.frac (21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_beecf77382ec26ba
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-139696921078023169 : Int) * (21006840292458627101284417495668680724970216751807677558455075147510051863409458352510980141 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-2934590910434229976231097157254939756741501341141547480669892996571622769010490599861077629626271638896886829 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH1) = N3.frac (-2934590910434229976231097157254939756741501341141547480669892996571622769010490599861077629626271638896886829) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-2934590910434229976231097157254939756741501341141547480669892996571622769010490599861077629626271638896886829 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH1)) = N3.frac (1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F00AtanDown ^ 2)) * q11EdgeS000G004082F00AtanH1)) = q11EdgeS000G004082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F00AtanDown ^ 2) 0 5 q11EdgeS000G004082F00AtanH1 q11EdgeS000G004082F00AtanH0 q11EdgeS000G004082F00AtanH1_exact hBridge33
theorem q11EdgeS000G004082F00AtanP0_exact : (q11EdgeS000G004082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_24ef7d8871515df4 : q11EdgeS000G004082F00AtanP1 = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanP1_exact : (q11EdgeS000G004082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G004082F00AtanP1 = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_24ef7d8871515df4
  have hBridge2 : q11EdgeS000G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge10 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (139696921078023169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F00AtanP0 * (q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139696921078023169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (139696921078023169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F00AtanP0 * (q11EdgeS000G004082F00AtanDown ^ 2)) = q11EdgeS000G004082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00AtanDown ^ 2) 0 q11EdgeS000G004082F00AtanP0 q11EdgeS000G004082F00AtanP1 q11EdgeS000G004082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_321dafbe6167bc4e : q11EdgeS000G004082F00AtanP2 = N3.frac (19515229758679433958012912900802561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanP2_exact : (q11EdgeS000G004082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G004082F00AtanP2 = N3.frac (19515229758679433958012912900802561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_321dafbe6167bc4e
  have hBridge2 : q11EdgeS000G004082F00AtanP1 = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_24ef7d8871515df4
  have hBridge3 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge10 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139696921078023169 : Int) * (139696921078023169 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (19515229758679433958012912900802561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F00AtanP1 * (q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (19515229758679433958012912900802561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19515229758679433958012912900802561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (19515229758679433958012912900802561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F00AtanP1 * (q11EdgeS000G004082F00AtanDown ^ 2)) = q11EdgeS000G004082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00AtanDown ^ 2) 1 q11EdgeS000G004082F00AtanP1 q11EdgeS000G004082F00AtanP2 q11EdgeS000G004082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b9759cf505e1e49 : q11EdgeS000G004082F00AtanP3 = N3.frac (2726217511417730019492521903013676608056279452535809) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanP3_exact : (q11EdgeS000G004082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G004082F00AtanP3 = N3.frac (2726217511417730019492521903013676608056279452535809) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5b9759cf505e1e49
  have hBridge2 : q11EdgeS000G004082F00AtanP2 = N3.frac (19515229758679433958012912900802561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_321dafbe6167bc4e
  have hBridge3 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge10 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19515229758679433958012912900802561 : Int) * (139696921078023169 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2726217511417730019492521903013676608056279452535809 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F00AtanP2 * (q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (2726217511417730019492521903013676608056279452535809) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2726217511417730019492521903013676608056279452535809 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2726217511417730019492521903013676608056279452535809 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F00AtanP2 * (q11EdgeS000G004082F00AtanDown ^ 2)) = q11EdgeS000G004082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00AtanDown ^ 2) 2 q11EdgeS000G004082F00AtanP2 q11EdgeS000G004082F00AtanP3 q11EdgeS000G004082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc4cfb417f6d8960 : q11EdgeS000G004082F00AtanP4 = N3.frac (380844192534047358156480271283309573710223733536540012780517904158721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanP4_exact : (q11EdgeS000G004082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G004082F00AtanP4 = N3.frac (380844192534047358156480271283309573710223733536540012780517904158721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bc4cfb417f6d8960
  have hBridge2 : q11EdgeS000G004082F00AtanP3 = N3.frac (2726217511417730019492521903013676608056279452535809) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5b9759cf505e1e49
  have hBridge3 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge10 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2726217511417730019492521903013676608056279452535809 : Int) * (139696921078023169 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (380844192534047358156480271283309573710223733536540012780517904158721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F00AtanP3 * (q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (380844192534047358156480271283309573710223733536540012780517904158721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (380844192534047358156480271283309573710223733536540012780517904158721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (380844192534047358156480271283309573710223733536540012780517904158721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F00AtanP3 * (q11EdgeS000G004082F00AtanDown ^ 2)) = q11EdgeS000G004082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00AtanDown ^ 2) 3 q11EdgeS000G004082F00AtanP3 q11EdgeS000G004082F00AtanP4 q11EdgeS000G004082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_598264940c5e9996 : q11EdgeS000G004082F00AtanP5 = N3.frac (53202761107452274399397045374969654788644311545089824168271429088782927341742691406849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanP5_exact : (q11EdgeS000G004082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G004082F00AtanP5 = N3.frac (53202761107452274399397045374969654788644311545089824168271429088782927341742691406849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_598264940c5e9996
  have hBridge2 : q11EdgeS000G004082F00AtanP4 = N3.frac (380844192534047358156480271283309573710223733536540012780517904158721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bc4cfb417f6d8960
  have hBridge3 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge10 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (380844192534047358156480271283309573710223733536540012780517904158721 : Int) * (139696921078023169 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (53202761107452274399397045374969654788644311545089824168271429088782927341742691406849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F00AtanP4 * (q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (53202761107452274399397045374969654788644311545089824168271429088782927341742691406849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53202761107452274399397045374969654788644311545089824168271429088782927341742691406849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (53202761107452274399397045374969654788644311545089824168271429088782927341742691406849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F00AtanP4 * (q11EdgeS000G004082F00AtanDown ^ 2)) = q11EdgeS000G004082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00AtanDown ^ 2) 4 q11EdgeS000G004082F00AtanP4 q11EdgeS000G004082F00AtanP5 q11EdgeS000G004082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e51c3332e0ec61e8 : q11EdgeS000G004082F00AtanP6 = N3.frac (7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanP6_exact : (q11EdgeS000G004082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G004082F00AtanP6 = N3.frac (7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e51c3332e0ec61e8
  have hBridge2 : q11EdgeS000G004082F00AtanP5 = N3.frac (53202761107452274399397045374969654788644311545089824168271429088782927341742691406849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_598264940c5e9996
  have hBridge3 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (373760513 : Int) * (373760513 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139696921078023169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F00AtanDown ^ 2) = (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanDown) := pow_two q11EdgeS000G004082F00AtanDown
  have hBridge10 : (q11EdgeS000G004082F00AtanDown ^ 2) = N3.frac (139696921078023169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53202761107452274399397045374969654788644311545089824168271429088782927341742691406849 : Int) * (139696921078023169 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F00AtanP5 * (q11EdgeS000G004082F00AtanDown ^ 2)) = N3.frac (7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F00AtanP5 * (q11EdgeS000G004082F00AtanDown ^ 2)) = q11EdgeS000G004082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F00AtanDown ^ 2) 5 q11EdgeS000G004082F00AtanP5 q11EdgeS000G004082F00AtanP6 q11EdgeS000G004082F00AtanP5_exact hBridge19
def q11EdgeS000G004082F00AtanSeries : QI := ⟨((109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Rat) / (6435 * 2 ^ 481)), ((109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS000G004082F00AtanShifted : QI := ⟨((109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Rat) / (6435 * 2 ^ 481)), ((109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS000G004082F00AtanPositive : QI := ⟨((1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877 : Rat) / (122737884521484375 * 2 ^ 481)), ((1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS000G004082F00AtanValue : QI := ⟨((431029687361 : Rat) / 274877906944), ((862059374723 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0552f597df9ccbf2 : q11EdgeS000G004082F00AtanSeries.lo = N3.frac (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0971e961716bd14 : q11EdgeS000G004082F00AtanSeries.hi = N3.frac (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanSeries_exact : atser q11EdgeS000G004082F00AtanRatio = q11EdgeS000G004082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082F00AtanRatio q11EdgeS000G004082F00AtanDown q11EdgeS000G004082F00AtanUp q11EdgeS000G004082F00AtanH0 q11EdgeS000G004082F00AtanP6 q11EdgeS000G004082F00AtanSeries
    q11EdgeS000G004082F00AtanDown_exact q11EdgeS000G004082F00AtanUp_exact q11EdgeS000G004082F00AtanH0_exact q11EdgeS000G004082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F00AtanDown = N3.frac (373760513) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G004082F00AtanUp = N3.frac (2990084105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082F00AtanH0 = N3.frac (1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_42ec70681463758f
  have hBridge7 : q11EdgeS000G004082F00AtanP6 = N3.frac (7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e51c3332e0ec61e8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (373760513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373760513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (373760513 : Int) * (1190426329765490152322643693803421897496429228889308034516630977757249539027323717332279887223641933921188303748051 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (444934355701856769028559448512181889563698804257862191195957701278241177175866033607179922108290554950695441978471364510163 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanH0) = N3.frac (444934355701856769028559448512181889563698804257862191195957701278241177175866033607179922108290554950695441978471364510163) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (373760513 : Int) * (7432261919560680909196267460279080411798441832459855505310099007234136736673795108089474378080427284481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2777886027805364831250503343639116217882036871900855645570576829024621657811343573256412393451696457106815498753 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanP6) = N3.frac (2777886027805364831250503343639116217882036871900855645570576829024621657811343573256412393451696457106815498753) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2777886027805364831250503343639116217882036871900855645570576829024621657811343573256412393451696457106815498753 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2777886027805364831250503343639116217882036871900855645570576829024621657811343573256412393451696457106815498753 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanP6) / (13 : Rat)) = N3.frac (2777886027805364831250503343639116217882036871900855645570576829024621657811343573256412393451696457106815498753) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((444934355701856769028559448512181889563698804257862191195957701278241177175866033607179922108290554950695441978471364510163 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2777886027805364831250503343639116217882036871900855645570576829024621657811343573256412393451696457106815498753 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanH0) - ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanP6) / (13 : Rat))) = N3.frac (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((444934355701856769028559448512181889563698804257862191195957701278241177175866033607179922108290554950695441978471364510163 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2777886027805364831250503343639116217882036871900855645570576829024621657811343573256412393451696457106815498753 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (109259440599069749251656543610937602487939328276133332205772569245084682677496951103610718365973158776823287814807337022759266505372285323609090031 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanH0) + ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanP6) / (13 : Rat))) = N3.frac (109259440599069749251656543610937602487939328276133332205772569245084682677496951103610718365973158776823287814807337022759266505372285323609090031) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2990084105 : Int) * 137438953472 - (373760513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G004082F00AtanUp - q11EdgeS000G004082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((109259440599069749251656543610937602487939328276133332205772569245084682677496951103610718365973158776823287814807337022759266505372285323609090031 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanH0) + ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F00AtanUp - q11EdgeS000G004082F00AtanDown)) = N3.frac (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082F00AtanSeries.lo = N3.frac (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0552f597df9ccbf2
  have hBridge52 : q11EdgeS000G004082F00AtanSeries.hi = N3.frac (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a0971e961716bd14
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanH0) - ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanP6) / (13 : Rat))) = q11EdgeS000G004082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanH0) + ((q11EdgeS000G004082F00AtanDown * q11EdgeS000G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F00AtanUp - q11EdgeS000G004082F00AtanDown)) = q11EdgeS000G004082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c2199247334d6e3b : q11EdgeS000G004082F00AtanShifted.lo = N3.frac (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a385cfcc9748793 : q11EdgeS000G004082F00AtanShifted.hi = N3.frac (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanShifted_exact : atanS q11EdgeS000G004082F00AtanReduced = q11EdgeS000G004082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082F00AtanReduced q11EdgeS000G004082F00AtanRatio q11EdgeS000G004082F00AtanIndex q11EdgeS000G004082F00AtanSeries q11EdgeS000G004082F00AtanShifted
    q11EdgeS000G004082F00AtanIndex_exact q11EdgeS000G004082F00AtanRatio_exact q11EdgeS000G004082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F00AtanSeries.lo = N3.frac (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0552f597df9ccbf2
  have hBridge5 : q11EdgeS000G004082F00AtanSeries.hi = N3.frac (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a0971e961716bd14
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082F00AtanSeries.lo) = N3.frac (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082F00AtanSeries.hi) = N3.frac (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082F00AtanShifted.lo = N3.frac (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c2199247334d6e3b
  have hBridge17 : q11EdgeS000G004082F00AtanShifted.hi = N3.frac (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a385cfcc9748793
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082F00AtanSeries.lo) = q11EdgeS000G004082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082F00AtanSeries.hi) = q11EdgeS000G004082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7f07af09551804b4 : q11EdgeS000G004082F00AtanPositive.lo = N3.frac (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b13075c7bb55489a : q11EdgeS000G004082F00AtanPositive.hi = N3.frac (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F00AtanPositive_exact : atanP q11EdgeS000G004082F00AtanMagnitude = q11EdgeS000G004082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082F00AtanMagnitude q11EdgeS000G004082F00AtanReduced q11EdgeS000G004082F00AtanShifted q11EdgeS000G004082F00AtanPositive
    q11EdgeS000G004082F00AtanReduced_exact q11EdgeS000G004082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F00AtanMagnitude = N3.frac (48440069450721288047) (131731105000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt7 : (1 : Int) * 131731105000000000 < (48440069450721288047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48308338345721288046 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082F00AtanShifted.lo = N3.frac (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c2199247334d6e3b
  have hBridge24 : q11EdgeS000G004082F00AtanShifted.hi = N3.frac (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a385cfcc9748793
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (109259440635610430430111468147538373611058931233677724049701410791267412612867371564624121776942216677941010817803484105074288810077716272672647151 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F00AtanShifted.hi) = N3.frac (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (109259440599069749251656543610934852380771800964950394207462366520028979460993769256521603494912424401382054584669813174489749325879749576265324561 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F00AtanShifted.lo) = N3.frac (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082F00AtanPositive.lo = N3.frac (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7f07af09551804b4
  have hBridge46 : q11EdgeS000G004082F00AtanPositive.hi = N3.frac (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b13075c7bb55489a
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F00AtanShifted.hi) = q11EdgeS000G004082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F00AtanShifted.lo) = q11EdgeS000G004082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082F00AtanValue_exact : atanI q11EdgeS000G004082F00AtanArgument = q11EdgeS000G004082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082F00AtanArgument q11EdgeS000G004082F00AtanMagnitude q11EdgeS000G004082F00AtanPositive q11EdgeS000G004082F00AtanValue
    q11EdgeS000G004082F00AtanMagnitude_exact q11EdgeS000G004082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F00AtanArgument = N3.frac (48440069450721288047) (131731105000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt7 : (0 : Int) * 131731105000000000 ≤ (48440069450721288047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48440069450721288047 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F00AtanPositive.lo = N3.frac (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7f07af09551804b4
  have hBridge10 : q11EdgeS000G004082F00AtanPositive.hi = N3.frac (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b13075c7bb55489a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1724118749444 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 639740633751474072900080928551745695259525189412434937415221484852008879657888860537514222074219984118348556704083215642890726436826159349511688199138270408343552 rfl
  have hInt13 : (1201638670678331716513557903759486197759687140126379841826210833168649111951730402540779031842724295132332283450632629852567977304589682972264816749518883887684877 : Int) * 1099511627776 < ((1724118749444 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126572992396116946117732875072179520556676175030355641647380559642210600448662949363691595080228366193445201755627920920685312820079210063710711800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS000G004082F00AtanPositive.lo) = N3.frac (1724118749444) 1099511627776 := root129_rdn_cert (1724118749444 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1724118749446 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 639740637964327785262473189186186777433664506205575633325206050035965678567479370811077986378241924452280891091735523035131841101823492953480589058772085415870463 rfl
  have hInt17 : (1201638670679028674700267106406684638718085823903348179488281323714908597705927720668601816069620232287699193507038066926747043056654587812347546085779912199594739 : Int) * 1099511627776 ≤ (1724118749446 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 126572988183263233755340614437738438382536858237214945737395994458253801539072439090127830776206425859512867367975613528444198155081876459741810941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS000G004082F00AtanPositive.hi) = N3.frac (1724118749446) 1099511627776 := root129_rup_cert (1724118749446 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082F00AtanValue.lo = N3.frac (431029687361) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G004082F00AtanValue.hi = N3.frac (862059374723) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724118749444 : Int) * 274877906944 = (431029687361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082F00AtanPositive.lo) = q11EdgeS000G004082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724118749446 : Int) * 549755813888 = (862059374723 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082F00AtanPositive.hi) = q11EdgeS000G004082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082F00 : EV := ⟨⟨((227438728819 : Rat) / 1099511627776), ((227438728823 : Rat) / 1099511627776)⟩, ⟨((2346156428949 : Rat) / 2199023255552), ((2346156428951 : Rat) / 2199023255552)⟩, ⟨((431029687361 : Rat) / 274877906944), ((862059374723 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G004082F00AtU_exact : edge q11EdgeS000G004082F00U q11EdgeS000G004082Y = q11EdgeS000G004082F00 := by
  refine q11Edge082_exact q11EdgeS000G004082F00U q11EdgeS000G004082Y q11EdgeS000G004082F00LogArgument q11EdgeS000G004082F00AtanArgument q11EdgeS000G004082F00LogValue q11EdgeS000G004082F00AtanValue q11EdgeS000G004082F00
    q11EdgeS000G004082F00LogArgument_exact q11EdgeS000G004082F00AtanArgument_exact q11EdgeS000G004082F00LogValue_exact q11EdgeS000G004082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F00U = N3.frac (145320208352163864141) (50000595632258045000) := rfl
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
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (145320208352163864141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145320208352163864141 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082F00LogValue.lo = N3.frac (2346156428949) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G004082F00LogValue.hi = N3.frac (2346156428951) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2346156428949 : Int) * (2199023255552 : Int) = (2346156428949 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.lo) = N3.frac (2346156428949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2346156428951 : Int) * (2199023255552 : Int) = (2346156428951 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.hi) = N3.frac (2346156428951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082F00AtanValue.lo = N3.frac (431029687361) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G004082F00AtanValue.hi = N3.frac (862059374723) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2346156428949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147133173397 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.lo) - (1 : Rat)) = N3.frac (147133173397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145320208352163864141 : Int) * (147133173397 : Int) * (109952472586787197904842915840000 : Int) = (21381423413567093462815303456977 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.lo) - (1 : Rat))) = N3.frac (21381423413567093462815303456977) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42950184604213749181579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (431029687361 : Int) * (42950184604213749181579264 : Int) = (532312659411272474109375 : Int) * 10000119126451609 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082F00AtanValue.lo) = N3.frac (532312659411272474109375) (42950184604213749181579264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42950184604213749181579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((21381423413567093462815303456977 : Int) * 42950184604213749181579264 + (532312659411272474109375 : Int) * 109952472586787197904842915840000) * (109952472586787197904842915840000 : Int) = (22744143821659950996535303456977 : Int) * 109952472586787197904842915840000 * 42950184604213749181579264 := rfl
  have hBridge57 : ((q11EdgeS000G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F00AtanValue.lo)) = N3.frac (22744143821659950996535303456977) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2346156428951 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147133173399 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.hi) - (1 : Rat)) = N3.frac (147133173399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (145320208352163864141 : Int) * (147133173399 : Int) * (109952472586787197904842915840000 : Int) = (21381423413857733879519631185259 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.hi) - (1 : Rat))) = N3.frac (21381423413857733879519631185259) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (862059374723 : Int) * (85900369208427498363158528 : Int) = (1064625318823779927328125 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082F00AtanValue.hi) = N3.frac (1064625318823779927328125) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((21381423413857733879519631185259 : Int) * 85900369208427498363158528 + (1064625318823779927328125 : Int) * 109952472586787197904842915840000) * (109952472586787197904842915840000 : Int) = (22744143821952172186499631185259 : Int) * 109952472586787197904842915840000 * 85900369208427498363158528 := rfl
  have hBridge77 : ((q11EdgeS000G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F00AtanValue.hi)) = N3.frac (22744143821952172186499631185259) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109952472586787197904842915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (227438728819 : Int) * 109952472586787197904842915840000 ≤ (22744143821659950996535303456977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79961219808471937703901661233152 rfl
  have hInt80 : (22744143821659950996535303456977 : Int) * 1099511627776 < ((227438728819 : Int)+1) * 109952472586787197904842915840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29991252778315260200941254606847 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F00AtanValue.lo))) = N3.frac (227438728819) 1099511627776 := root129_rdn_cert (227438728819 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (109952472586787197904842915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((227438728823 : Int)-1) * 109952472586787197904842915840000 < (22744143821952172186499631185259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71404398296428039886246965673983 rfl
  have hInt84 : (22744143821952172186499631185259 : Int) * 1099511627776 ≤ (227438728823 : Int) * 109952472586787197904842915840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38548074290359158018595950166016 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F00AtanValue.hi))) = N3.frac (227438728823) 1099511627776 := root129_rup_cert (227438728823 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082F00.g.lo = N3.frac (227438728819) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (227438728819 : Int) * 1099511627776 = (227438728819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F00AtanValue.lo))) = q11EdgeS000G004082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082F00.g.hi = N3.frac (227438728823) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (227438728823 : Int) * 1099511627776 = (227438728823 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F00AtanValue.hi))) = q11EdgeS000G004082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082F00.l.lo = N3.frac (2346156428949) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2346156428949 : Int) * 2199023255552 = (2346156428949 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.lo) = q11EdgeS000G004082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082F00.l.hi = N3.frac (2346156428951) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2346156428951 : Int) * 2199023255552 = (2346156428951 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F00LogValue.hi) = q11EdgeS000G004082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082F00.a.lo = N3.frac (431029687361) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (431029687361 : Int) * 274877906944 = (431029687361 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G004082F00AtanValue.lo = q11EdgeS000G004082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082F00.a.hi = N3.frac (862059374723) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (862059374723 : Int) * 549755813888 = (862059374723 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G004082F00AtanValue.hi = q11EdgeS000G004082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082F00_exact : edge (q11EdgeS000G004082X + frequencyEdge 0) q11EdgeS000G004082Y = q11EdgeS000G004082F00 := by
  rw [q11EdgeS000G004082F00U_exact]
  exact q11EdgeS000G004082F00AtU_exact

end Li2Lean.P0.Q11Data
end
