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
def q11EdgeS000G004082P00U : Rat := ((107819761627970330391 : Rat) / 50000595632258045000)
def q11EdgeS000G004082P00LogArgument : Rat := ((11625257175268563959269048953381698212881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082P00AtanArgument : Rat := ((35939920542656776797 : Rat) / 131731105000000000)
theorem q11EdgeS000G004082P00U_exact : q11EdgeS000G004082X - pinnedEdge 0 = q11EdgeS000G004082P00U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (8 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (107819761627970330391 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 0) = N3.frac (107819761627970330391) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P00U = N3.frac (107819761627970330391) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (107819761627970330391 : Int) * 50000595632258045000 = (107819761627970330391 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 0) = q11EdgeS000G004082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P00LogArgument_exact : q11EdgeS000G004082P00U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P00LogArgument := by
  have hBridge1 : q11EdgeS000G004082P00U = N3.frac (107819761627970330391) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107819761627970330391 : Int) * (107819761627970330391 : Int) * (2500059563580582286823785467222025000000 : Int) = (11625100997512343270044048953381698212881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082P00U * q11EdgeS000G004082P00U) = N3.frac (11625100997512343270044048953381698212881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00U ^ 2) = (q11EdgeS000G004082P00U * q11EdgeS000G004082P00U) := pow_two q11EdgeS000G004082P00U
  have hBridge8 : (q11EdgeS000G004082P00U ^ 2) = N3.frac (11625100997512343270044048953381698212881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11625100997512343270044048953381698212881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (11625257175268563959269048953381698212881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P00U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (11625257175268563959269048953381698212881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P00LogArgument = N3.frac (11625257175268563959269048953381698212881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11625257175268563959269048953381698212881 : Int) * 2500059563580582286823785467222025000000 = (11625257175268563959269048953381698212881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082P00U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P00AtanArgument_exact : q11EdgeS000G004082P00U / q11EdgeS000G004082Y = q11EdgeS000G004082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P00U = N3.frac (107819761627970330391) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (107819761627970330391 : Int) * 10000119126451609 * (131731105000000000 : Int) = (35939920542656776797 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P00U / q11EdgeS000G004082Y) = N3.frac (35939920542656776797) (131731105000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P00AtanArgument = N3.frac (35939920542656776797) (131731105000000000) := rfl
  have hInt10 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35939920542656776797 : Int) * 131731105000000000 = (35939920542656776797 : Int) * 131731105000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P00U / q11EdgeS000G004082Y) = q11EdgeS000G004082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P00LogK : Int := 2
def q11EdgeS000G004082P00LogDown : Rat := ((19971563919 : Rat) / 17179869184)
def q11EdgeS000G004082P00LogUp : Rat := ((1278180090817 : Rat) / 1099511627776)
def q11EdgeS000G004082P00LogY : Rat := ((2791694735 : Rat) / 37151433103)
theorem q11EdgeS000G004082P00LogK_exact : logRed q11EdgeS000G004082P00LogArgument = q11EdgeS000G004082P00LogK := by
  have hBridge1 : q11EdgeS000G004082P00LogArgument = N3.frac (11625257175268563959269048953381698212881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-428878706072146926092825196236736630479 : Int) * 11625257175268563959269048953381698212881 + (1994282587389410265184283418087343961839 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P00LogArgument.num = (11625257175268563959269048953381698212881 : Int) ∧ q11EdgeS000G004082P00LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-428878706072146926092825196236736630479) (1994282587389410265184283418087343961839) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 11625257175268563959269048953381698212881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11625257175268563959269048953381698212881 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11625257175268563959269048953381698212881 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (11625257175268563959269048953381698212881 : Int) * 1 * (20000476508644658294590283737776200000000 : Int) = (11625257175268563959269048953381698212881 : Int) * 2500059563580582286823785467222025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P00LogArgument / pow2z (3 : Int)) = N3.frac (11625257175268563959269048953381698212881) (20000476508644658294590283737776200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (11625257175268563959269048953381698212881 : Int) * 3 ≤ (4 : Int) * 20000476508644658294590283737776200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45126134508772941300553988090959705361357 rfl
  have hBridge42 : (q11EdgeS000G004082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (20000476508644658294590283737776200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20000476508644658294590283737776199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (11625257175268563959269048953381698212881 : Int) * 3 < (2 : Int) * 20000476508644658294590283737776200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5125181491483624711373420615407305361356 rfl
  have hBridge46 : (q11EdgeS000G004082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11625257175268563959269048953381698212881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G004082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS000G004082P00LogDown_exact : rdn (q11EdgeS000G004082P00LogArgument / pow2z q11EdgeS000G004082P00LogK) = q11EdgeS000G004082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogArgument = N3.frac (11625257175268563959269048953381698212881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10000238254322329147295141868888100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11625257175268563959269048953381698212881 : Int) * 1 * (10000238254322329147295141868888100000000 : Int) = (11625257175268563959269048953381698212881 : Int) * 2500059563580582286823785467222025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P00LogArgument / pow2z q11EdgeS000G004082P00LogK) = N3.frac (11625257175268563959269048953381698212881) (10000238254322329147295141868888100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10000238254322329147295141868888100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278180090816 : Int) * 10000238254322329147295141868888100000000 ≤ (11625257175268563959269048953381698212881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2810514791531103137144518950288880582656 rfl
  have hInt18 : (11625257175268563959269048953381698212881 : Int) * 1099511627776 < ((1278180090816 : Int)+1) * 10000238254322329147295141868888100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7189723462791226010150622918599219417343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P00LogArgument / pow2z q11EdgeS000G004082P00LogK)) = N3.frac (1278180090816) 1099511627776 := root129_rdn_cert (1278180090816 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P00LogDown = N3.frac (19971563919) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278180090816 : Int) * 17179869184 = (19971563919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P00LogArgument / pow2z q11EdgeS000G004082P00LogK)) = q11EdgeS000G004082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P00LogUp_exact : rup (q11EdgeS000G004082P00LogArgument / pow2z q11EdgeS000G004082P00LogK) = q11EdgeS000G004082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogArgument = N3.frac (11625257175268563959269048953381698212881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10000238254322329147295141868888100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11625257175268563959269048953381698212881 : Int) * 1 * (10000238254322329147295141868888100000000 : Int) = (11625257175268563959269048953381698212881 : Int) * 2500059563580582286823785467222025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P00LogArgument / pow2z q11EdgeS000G004082P00LogK) = N3.frac (11625257175268563959269048953381698212881) (10000238254322329147295141868888100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10000238254322329147295141868888100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278180090817 : Int)-1) * 10000238254322329147295141868888100000000 < (11625257175268563959269048953381698212881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2810514791531103137144518950288880582655 rfl
  have hInt18 : (11625257175268563959269048953381698212881 : Int) * 1099511627776 ≤ (1278180090817 : Int) * 10000238254322329147295141868888100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7189723462791226010150622918599219417344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P00LogArgument / pow2z q11EdgeS000G004082P00LogK)) = N3.frac (1278180090817) 1099511627776 := root129_rup_cert (1278180090817 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P00LogUp = N3.frac (1278180090817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278180090817 : Int) * 1099511627776 = (1278180090817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P00LogArgument / pow2z q11EdgeS000G004082P00LogK)) = q11EdgeS000G004082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P00LogY_exact : logCoordinate q11EdgeS000G004082P00LogDown = q11EdgeS000G004082P00LogY := by
  have hBridge1 : q11EdgeS000G004082P00LogDown = N3.frac (19971563919) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19971563919 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (2791694735 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P00LogDown - (1 : Rat)) = N3.frac (2791694735) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((19971563919 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (37151433103 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P00LogDown + (1 : Rat)) = N3.frac (37151433103) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2791694735 : Int) * 17179869184 * (37151433103 : Int) = (2791694735 : Int) * 17179869184 * (37151433103 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P00LogDown - (1 : Rat)) / (q11EdgeS000G004082P00LogDown + (1 : Rat))) = N3.frac (2791694735) (37151433103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P00LogDown = ((q11EdgeS000G004082P00LogDown - (1 : Rat)) / (q11EdgeS000G004082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P00LogDown = N3.frac (2791694735) (37151433103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt23 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2791694735 : Int) * 37151433103 = (2791694735 : Int) * 37151433103 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P00LogDown = q11EdgeS000G004082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P00LogH0 : Rat := ((3477830229811812161119350453519520773766544109051206402835913436282599020125879637756017726594521431746151932 : Rat) / 3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957)
def q11EdgeS000G004082P00LogH1 : Rat := ((841184704815317198824934275196071208400701107826415229443651889850633010981300573615431 : Rat) / 2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573)
def q11EdgeS000G004082P00LogH2 : Rat := ((1829542322091065639564543645606984601905651641952268315617579205472 : Rat) / 9110803206575692947566913931249889278251920328627655010456790482985)
def q11EdgeS000G004082P00LogH3 : Rat := ((189430279762486991594472258401297731672073519 : Rat) / 1320187204875248058501616965616635340392412533)
def q11EdgeS000G004082P00LogH4 : Rat := ((15252660833114366776724 : Rat) / 136642669179061736652291)
def q11EdgeS000G004082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P00LogP1 : Rat := ((7793559493426720225 : Rat) / 1380228981606684208609)
def q11EdgeS000G004082P00LogP2 : Rat := ((60739569577581755969989782000424050625 : Rat) / 1905032041667024615442448723833528629714881)
def q11EdgeS000G004082P00LogP3 : Rat := ((473377449108015097020072130485814522796903234103111390625 : Rat) / 2629380434798179782847594208152926198629702836544777780795610529)
def q11EdgeS000G004082P00LogP4 : Rat := ((3689295312469895173361397415596256485018206243622867296601607318932562890625 : Rat) / 3629147079778032210552058258411011383935708388880252202888977881648293201167352844161)
def q11EdgeS000G004082P00LogP5 : Rat := ((28752742506554449730894198522169060495574106624263546228683858107476133753546539449639150390625 : Rat) / 5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049)
def q11EdgeS000G004082P00LogP6 : Rat := ((224086209324011423173365755034995614220747512149233339127283162155387513871380644922477669813231521376621337890625 : Rat) / 6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841)
theorem q11EdgeS000G004082P00LogH6_exact : hsum (q11EdgeS000G004082P00LogY ^ 2) 6 0 = q11EdgeS000G004082P00LogH6 := by
  have hBridge1 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt2 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge6 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge8 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P00LogH5_exact : hsum (q11EdgeS000G004082P00LogY ^ 2) 5 1 = q11EdgeS000G004082P00LogH5 := by
  have hBridge1 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt2 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge6 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge8 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7793559493426720225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1380228981606684208609 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH6)) = q11EdgeS000G004082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 5 0 q11EdgeS000G004082P00LogH6 q11EdgeS000G004082P00LogH5 q11EdgeS000G004082P00LogH6_exact hBridge32
theorem q11EdgeS000G004082P00LogH4_exact : hsum (q11EdgeS000G004082P00LogY ^ 2) 4 2 = q11EdgeS000G004082P00LogH4 := by
  have hBridge1 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt2 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge6 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge8 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogH4 = N3.frac (15252660833114366776724) (136642669179061736652291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15182518797673526294699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7793559493426720225 : Int) * (1 : Int) * (15182518797673526294699 : Int) = (7793559493426720225 : Int) * 1380228981606684208609 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH5) = N3.frac (7793559493426720225) (15182518797673526294699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15182518797673526294699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136642669179061736652291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15182518797673526294699 + (7793559493426720225 : Int) * 9) * (136642669179061736652291 : Int) = (15252660833114366776724 : Int) * 9 * 15182518797673526294699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH5)) = N3.frac (15252660833114366776724) (136642669179061736652291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136642669179061736652291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136642669179061736652291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15252660833114366776724 : Int) * 136642669179061736652291 = (15252660833114366776724 : Int) * 136642669179061736652291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH5)) = q11EdgeS000G004082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 4 1 q11EdgeS000G004082P00LogH5 q11EdgeS000G004082P00LogH4 q11EdgeS000G004082P00LogH5_exact hBridge32
theorem q11EdgeS000G004082P00LogH3_exact : hsum (q11EdgeS000G004082P00LogY ^ 2) 3 3 = q11EdgeS000G004082P00LogH3 := by
  have hBridge1 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt2 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge6 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge8 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogH3 = N3.frac (189430279762486991594472258401297731672073519) (1320187204875248058501616965616635340392412533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P00LogH4 = N3.frac (15252660833114366776724) (136642669179061736652291) := rfl
  have hInt19 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136642669179061736652291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188598172125035436928802423659519334341773219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7793559493426720225 : Int) * (15252660833114366776724 : Int) * (188598172125035436928802423659519334341773219 : Int) = (118872519635936380809976391682628190042900 : Int) * 1380228981606684208609 * 136642669179061736652291 := rfl
  have hBridge23 : ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH4) = N3.frac (118872519635936380809976391682628190042900) (188598172125035436928802423659519334341773219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188598172125035436928802423659519334341773219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1320187204875248058501616965616635340392412533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188598172125035436928802423659519334341773219 + (118872519635936380809976391682628190042900 : Int) * 7) * (1320187204875248058501616965616635340392412533 : Int) = (189430279762486991594472258401297731672073519 : Int) * 7 * 188598172125035436928802423659519334341773219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH4)) = N3.frac (189430279762486991594472258401297731672073519) (1320187204875248058501616965616635340392412533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1320187204875248058501616965616635340392412533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1320187204875248058501616965616635340392412533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189430279762486991594472258401297731672073519 : Int) * 1320187204875248058501616965616635340392412533 = (189430279762486991594472258401297731672073519 : Int) * 1320187204875248058501616965616635340392412533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH4)) = q11EdgeS000G004082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 3 2 q11EdgeS000G004082P00LogH4 q11EdgeS000G004082P00LogH3 q11EdgeS000G004082P00LogH4_exact hBridge32
theorem q11EdgeS000G004082P00LogH2_exact : hsum (q11EdgeS000G004082P00LogY ^ 2) 2 4 = q11EdgeS000G004082P00LogH2 := by
  have hBridge1 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt2 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge6 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge8 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogH2 = N3.frac (1829542322091065639564543645606984601905651641952268315617579205472) (9110803206575692947566913931249889278251920328627655010456790482985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P00LogH3 = N3.frac (189430279762486991594472258401297731672073519) (1320187204875248058501616965616635340392412533) := rfl
  have hInt19 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1320187204875248058501616965616635340392412533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1822160641315138589513382786249977855650384065725531002091358096597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7793559493426720225 : Int) * (189430279762486991594472258401297731672073519 : Int) * (1822160641315138589513382786249977855650384065725531002091358096597 : Int) = (1476336155185410010232171871401349251053515245347462705244221775 : Int) * 1380228981606684208609 * 1320187204875248058501616965616635340392412533 := rfl
  have hBridge23 : ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH3) = N3.frac (1476336155185410010232171871401349251053515245347462705244221775) (1822160641315138589513382786249977855650384065725531002091358096597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1822160641315138589513382786249977855650384065725531002091358096597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9110803206575692947566913931249889278251920328627655010456790482985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1822160641315138589513382786249977855650384065725531002091358096597 + (1476336155185410010232171871401349251053515245347462705244221775 : Int) * 5) * (9110803206575692947566913931249889278251920328627655010456790482985 : Int) = (1829542322091065639564543645606984601905651641952268315617579205472 : Int) * 5 * 1822160641315138589513382786249977855650384065725531002091358096597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH3)) = N3.frac (1829542322091065639564543645606984601905651641952268315617579205472) (9110803206575692947566913931249889278251920328627655010456790482985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9110803206575692947566913931249889278251920328627655010456790482985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9110803206575692947566913931249889278251920328627655010456790482985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1829542322091065639564543645606984601905651641952268315617579205472 : Int) * 9110803206575692947566913931249889278251920328627655010456790482985 = (1829542322091065639564543645606984601905651641952268315617579205472 : Int) * 9110803206575692947566913931249889278251920328627655010456790482985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH3)) = q11EdgeS000G004082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 2 3 q11EdgeS000G004082P00LogH3 q11EdgeS000G004082P00LogH2 q11EdgeS000G004082P00LogH3_exact hBridge32
theorem q11EdgeS000G004082P00LogH1_exact : hsum (q11EdgeS000G004082P00LogY ^ 2) 1 5 = q11EdgeS000G004082P00LogH1 := by
  have hBridge1 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt2 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge6 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge8 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogH1 = N3.frac (841184704815317198824934275196071208400701107826415229443651889850633010981300573615431) (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P00LogH2 = N3.frac (1829542322091065639564543645606984601905651641952268315617579205472) (9110803206575692947566913931249889278251920328627655010456790482985) := rfl
  have hInt19 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9110803206575692947566913931249889278251920328627655010456790482985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7793559493426720225 : Int) * (1829542322091065639564543645606984601905651641952268315617579205472 : Int) * (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 : Int) = (2851729386591758187408817503127578711552469995076970576297999189877281511642066614240 : Int) * 1380228981606684208609 * 9110803206575692947566913931249889278251920328627655010456790482985 := rfl
  have hBridge23 : ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH2) = N3.frac (2851729386591758187408817503127578711552469995076970576297999189877281511642066614240) (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 + (2851729386591758187408817503127578711552469995076970576297999189877281511642066614240 : Int) * 3) * (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 : Int) = (841184704815317198824934275196071208400701107826415229443651889850633010981300573615431 : Int) * 3 * 2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH2)) = N3.frac (841184704815317198824934275196071208400701107826415229443651889850633010981300573615431) (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (841184704815317198824934275196071208400701107826415229443651889850633010981300573615431 : Int) * 2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 = (841184704815317198824934275196071208400701107826415229443651889850633010981300573615431 : Int) * 2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH2)) = q11EdgeS000G004082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 1 4 q11EdgeS000G004082P00LogH2 q11EdgeS000G004082P00LogH1 q11EdgeS000G004082P00LogH2_exact hBridge32
theorem q11EdgeS000G004082P00LogH0_exact : hsum (q11EdgeS000G004082P00LogY ^ 2) 0 6 = q11EdgeS000G004082P00LogH0 := by
  have hBridge1 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt2 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge6 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge8 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P00LogH0 = N3.frac (3477830229811812161119350453519520773766544109051206402835913436282599020125879637756017726594521431746151932) (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P00LogH1 = N3.frac (841184704815317198824934275196071208400701107826415229443651889850633010981300573615431) (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573) := rfl
  have hInt19 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7793559493426720225 : Int) * (841184704815317198824934275196071208400701107826415229443651889850633010981300573615431 : Int) * (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 : Int) = (6555823041938768693213585704084360892057144891920944074479783462384413014051225665825255652902288779791975 : Int) * 1380228981606684208609 * 2514998926286176321912576373078830889067445913494014776602061671982267188408975521003573 := rfl
  have hBridge23 : ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH1) = N3.frac (6555823041938768693213585704084360892057144891920944074479783462384413014051225665825255652902288779791975) (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 + (6555823041938768693213585704084360892057144891920944074479783462384413014051225665825255652902288779791975 : Int) * 1) * (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 : Int) = (3477830229811812161119350453519520773766544109051206402835913436282599020125879637756017726594521431746151932 : Int) * 1 * 3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH1)) = N3.frac (3477830229811812161119350453519520773766544109051206402835913436282599020125879637756017726594521431746151932) (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3477830229811812161119350453519520773766544109051206402835913436282599020125879637756017726594521431746151932 : Int) * 3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 = (3477830229811812161119350453519520773766544109051206402835913436282599020125879637756017726594521431746151932 : Int) * 3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P00LogY ^ 2) * q11EdgeS000G004082P00LogH1)) = q11EdgeS000G004082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 0 5 q11EdgeS000G004082P00LogH1 q11EdgeS000G004082P00LogH0 q11EdgeS000G004082P00LogH1_exact hBridge32
theorem q11EdgeS000G004082P00LogP0_exact : (q11EdgeS000G004082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P00LogP0 := by
  have hBridge1 : q11EdgeS000G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P00LogP1_exact : (q11EdgeS000G004082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P00LogP1 := by
  have hBridge1 : q11EdgeS000G004082P00LogP1 = N3.frac (7793559493426720225) (1380228981606684208609) := rfl
  have hBridge2 : q11EdgeS000G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt4 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge8 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge10 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7793559493426720225 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 1 * 1380228981606684208609 := rfl
  have hBridge15 : (q11EdgeS000G004082P00LogP0 * (q11EdgeS000G004082P00LogY ^ 2)) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7793559493426720225 : Int) * 1380228981606684208609 = (7793559493426720225 : Int) * 1380228981606684208609 := rfl
  have hBridge19 : (q11EdgeS000G004082P00LogP0 * (q11EdgeS000G004082P00LogY ^ 2)) = q11EdgeS000G004082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 0 q11EdgeS000G004082P00LogP0 q11EdgeS000G004082P00LogP1 q11EdgeS000G004082P00LogP0_exact hBridge19
theorem q11EdgeS000G004082P00LogP2_exact : (q11EdgeS000G004082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P00LogP2 := by
  have hBridge1 : q11EdgeS000G004082P00LogP2 = N3.frac (60739569577581755969989782000424050625) (1905032041667024615442448723833528629714881) := rfl
  have hBridge2 : q11EdgeS000G004082P00LogP1 = N3.frac (7793559493426720225) (1380228981606684208609) := rfl
  have hBridge3 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt4 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge8 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge10 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge9.trans hBridge8
  have hInt11 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1905032041667024615442448723833528629714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7793559493426720225 : Int) * (7793559493426720225 : Int) * (1905032041667024615442448723833528629714881 : Int) = (60739569577581755969989782000424050625 : Int) * 1380228981606684208609 * 1380228981606684208609 := rfl
  have hBridge15 : (q11EdgeS000G004082P00LogP1 * (q11EdgeS000G004082P00LogY ^ 2)) = N3.frac (60739569577581755969989782000424050625) (1905032041667024615442448723833528629714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1905032041667024615442448723833528629714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1905032041667024615442448723833528629714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60739569577581755969989782000424050625 : Int) * 1905032041667024615442448723833528629714881 = (60739569577581755969989782000424050625 : Int) * 1905032041667024615442448723833528629714881 := rfl
  have hBridge19 : (q11EdgeS000G004082P00LogP1 * (q11EdgeS000G004082P00LogY ^ 2)) = q11EdgeS000G004082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 1 q11EdgeS000G004082P00LogP1 q11EdgeS000G004082P00LogP2 q11EdgeS000G004082P00LogP1_exact hBridge19
theorem q11EdgeS000G004082P00LogP3_exact : (q11EdgeS000G004082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P00LogP3 := by
  have hBridge1 : q11EdgeS000G004082P00LogP3 = N3.frac (473377449108015097020072130485814522796903234103111390625) (2629380434798179782847594208152926198629702836544777780795610529) := rfl
  have hBridge2 : q11EdgeS000G004082P00LogP2 = N3.frac (60739569577581755969989782000424050625) (1905032041667024615442448723833528629714881) := rfl
  have hBridge3 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt4 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge8 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge10 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge9.trans hBridge8
  have hInt11 : (1905032041667024615442448723833528629714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2629380434798179782847594208152926198629702836544777780795610529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60739569577581755969989782000424050625 : Int) * (7793559493426720225 : Int) * (2629380434798179782847594208152926198629702836544777780795610529 : Int) = (473377449108015097020072130485814522796903234103111390625 : Int) * 1905032041667024615442448723833528629714881 * 1380228981606684208609 := rfl
  have hBridge15 : (q11EdgeS000G004082P00LogP2 * (q11EdgeS000G004082P00LogY ^ 2)) = N3.frac (473377449108015097020072130485814522796903234103111390625) (2629380434798179782847594208152926198629702836544777780795610529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2629380434798179782847594208152926198629702836544777780795610529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2629380434798179782847594208152926198629702836544777780795610529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473377449108015097020072130485814522796903234103111390625 : Int) * 2629380434798179782847594208152926198629702836544777780795610529 = (473377449108015097020072130485814522796903234103111390625 : Int) * 2629380434798179782847594208152926198629702836544777780795610529 := rfl
  have hBridge19 : (q11EdgeS000G004082P00LogP2 * (q11EdgeS000G004082P00LogY ^ 2)) = q11EdgeS000G004082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 2 q11EdgeS000G004082P00LogP2 q11EdgeS000G004082P00LogP3 q11EdgeS000G004082P00LogP2_exact hBridge19
theorem q11EdgeS000G004082P00LogP4_exact : (q11EdgeS000G004082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P00LogP4 := by
  have hBridge1 : q11EdgeS000G004082P00LogP4 = N3.frac (3689295312469895173361397415596256485018206243622867296601607318932562890625) (3629147079778032210552058258411011383935708388880252202888977881648293201167352844161) := rfl
  have hBridge2 : q11EdgeS000G004082P00LogP3 = N3.frac (473377449108015097020072130485814522796903234103111390625) (2629380434798179782847594208152926198629702836544777780795610529) := rfl
  have hBridge3 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt4 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge8 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge10 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge9.trans hBridge8
  have hInt11 : (2629380434798179782847594208152926198629702836544777780795610529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3629147079778032210552058258411011383935708388880252202888977881648293201167352844161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (473377449108015097020072130485814522796903234103111390625 : Int) * (7793559493426720225 : Int) * (3629147079778032210552058258411011383935708388880252202888977881648293201167352844161 : Int) = (3689295312469895173361397415596256485018206243622867296601607318932562890625 : Int) * 2629380434798179782847594208152926198629702836544777780795610529 * 1380228981606684208609 := rfl
  have hBridge15 : (q11EdgeS000G004082P00LogP3 * (q11EdgeS000G004082P00LogY ^ 2)) = N3.frac (3689295312469895173361397415596256485018206243622867296601607318932562890625) (3629147079778032210552058258411011383935708388880252202888977881648293201167352844161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3629147079778032210552058258411011383935708388880252202888977881648293201167352844161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3629147079778032210552058258411011383935708388880252202888977881648293201167352844161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3689295312469895173361397415596256485018206243622867296601607318932562890625 : Int) * 3629147079778032210552058258411011383935708388880252202888977881648293201167352844161 = (3689295312469895173361397415596256485018206243622867296601607318932562890625 : Int) * 3629147079778032210552058258411011383935708388880252202888977881648293201167352844161 := rfl
  have hBridge19 : (q11EdgeS000G004082P00LogP3 * (q11EdgeS000G004082P00LogY ^ 2)) = q11EdgeS000G004082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 3 q11EdgeS000G004082P00LogP3 q11EdgeS000G004082P00LogP4 q11EdgeS000G004082P00LogP3_exact hBridge19
theorem q11EdgeS000G004082P00LogP5_exact : (q11EdgeS000G004082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P00LogP5 := by
  have hBridge1 : q11EdgeS000G004082P00LogP5 = N3.frac (28752742506554449730894198522169060495574106624263546228683858107476133753546539449639150390625) (5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049) := rfl
  have hBridge2 : q11EdgeS000G004082P00LogP4 = N3.frac (3689295312469895173361397415596256485018206243622867296601607318932562890625) (3629147079778032210552058258411011383935708388880252202888977881648293201167352844161) := rfl
  have hBridge3 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt4 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge8 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge10 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge9.trans hBridge8
  have hInt11 : (3629147079778032210552058258411011383935708388880252202888977881648293201167352844161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3689295312469895173361397415596256485018206243622867296601607318932562890625 : Int) * (7793559493426720225 : Int) * (5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049 : Int) = (28752742506554449730894198522169060495574106624263546228683858107476133753546539449639150390625 : Int) * 3629147079778032210552058258411011383935708388880252202888977881648293201167352844161 * 1380228981606684208609 := rfl
  have hBridge15 : (q11EdgeS000G004082P00LogP4 * (q11EdgeS000G004082P00LogY ^ 2)) = N3.frac (28752742506554449730894198522169060495574106624263546228683858107476133753546539449639150390625) (5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28752742506554449730894198522169060495574106624263546228683858107476133753546539449639150390625 : Int) * 5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049 = (28752742506554449730894198522169060495574106624263546228683858107476133753546539449639150390625 : Int) * 5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049 := rfl
  have hBridge19 : (q11EdgeS000G004082P00LogP4 * (q11EdgeS000G004082P00LogY ^ 2)) = q11EdgeS000G004082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 4 q11EdgeS000G004082P00LogP4 q11EdgeS000G004082P00LogP5 q11EdgeS000G004082P00LogP4_exact hBridge19
theorem q11EdgeS000G004082P00LogP6_exact : (q11EdgeS000G004082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P00LogP6 := by
  have hBridge1 : q11EdgeS000G004082P00LogP6 = N3.frac (224086209324011423173365755034995614220747512149233339127283162155387513871380644922477669813231521376621337890625) (6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841) := rfl
  have hBridge2 : q11EdgeS000G004082P00LogP5 = N3.frac (28752742506554449730894198522169060495574106624263546228683858107476133753546539449639150390625) (5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049) := rfl
  have hBridge3 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hInt4 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge8 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge10 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge9.trans hBridge8
  have hInt11 : (5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28752742506554449730894198522169060495574106624263546228683858107476133753546539449639150390625 : Int) * (7793559493426720225 : Int) * (6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841 : Int) = (224086209324011423173365755034995614220747512149233339127283162155387513871380644922477669813231521376621337890625 : Int) * 5009053978022905328176243676501351245129129818411667328660077421096990775053143451789599525168281591582049 * 1380228981606684208609 := rfl
  have hBridge15 : (q11EdgeS000G004082P00LogP5 * (q11EdgeS000G004082P00LogY ^ 2)) = N3.frac (224086209324011423173365755034995614220747512149233339127283162155387513871380644922477669813231521376621337890625) (6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224086209324011423173365755034995614220747512149233339127283162155387513871380644922477669813231521376621337890625 : Int) * 6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841 = (224086209324011423173365755034995614220747512149233339127283162155387513871380644922477669813231521376621337890625 : Int) * 6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841 := rfl
  have hBridge19 : (q11EdgeS000G004082P00LogP5 * (q11EdgeS000G004082P00LogY ^ 2)) = q11EdgeS000G004082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00LogY ^ 2) 5 q11EdgeS000G004082P00LogP5 q11EdgeS000G004082P00LogP6 q11EdgeS000G004082P00LogP5_exact hBridge19
def q11EdgeS000G004082P00LogPositive : QI := ⟨((422450376515 : Rat) / 274877906944), ((844900753031 : Rat) / 549755813888)⟩
theorem q11EdgeS000G004082P00LogPositive_exact : logPos q11EdgeS000G004082P00LogArgument q11EdgeS000G004082P00LogK = q11EdgeS000G004082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P00LogArgument q11EdgeS000G004082P00LogK q11EdgeS000G004082P00LogDown q11EdgeS000G004082P00LogUp q11EdgeS000G004082P00LogY q11EdgeS000G004082P00LogH0 q11EdgeS000G004082P00LogP6 q11EdgeS000G004082P00LogPositive
    q11EdgeS000G004082P00LogDown_exact q11EdgeS000G004082P00LogUp_exact q11EdgeS000G004082P00LogY_exact q11EdgeS000G004082P00LogH0_exact q11EdgeS000G004082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P00LogDown = N3.frac (19971563919) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G004082P00LogUp = N3.frac (1278180090817) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082P00LogY = N3.frac (2791694735) (37151433103) := rfl
  have hBridge7 : q11EdgeS000G004082P00LogH0 = N3.frac (3477830229811812161119350453519520773766544109051206402835913436282599020125879637756017726594521431746151932) (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957) := rfl
  have hBridge8 : q11EdgeS000G004082P00LogP6 = N3.frac (224086209324011423173365755034995614220747512149233339127283162155387513871380644922477669813231521376621337890625) (6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (19971563919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19971563918 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (37151433103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37151433102 rfl
  have hInt15 : (0 : Int) * 37151433103 ≤ (2791694735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2791694735 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G004082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2791694735 : Int) * (3477830229811812161119350453519520773766544109051206402835913436282599020125879637756017726594521431746151932 : Int) * (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 : Int) = (9709040341789476051005862367710308363847187308383518760195308608985889656601577221967181901900594960850394205074478020 : Int) * 37151433103 * 3471274406769873392426136867815436412874486964159285458761433652820214607111828412090192470941619142966359957 := rfl
  have hBridge21 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0) = N3.frac (9709040341789476051005862367710308363847187308383518760195308608985889656601577221967181901900594960850394205074478020) (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9709040341789476051005862367710308363847187308383518760195308608985889656601577221967181901900594960850394205074478020 : Int) * (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 : Int) = (19418080683578952102011724735420616727694374616767037520390617217971779313203154443934363803801189921700788410148956040 : Int) * 1 * 128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) = N3.frac (19418080683578952102011724735420616727694374616767037520390617217971779313203154443934363803801189921700788410148956040) (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (256851688604247993859860462423906697979567216563321343159419572985949706653888186581927862715843018879757785386554318463363035700835116623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2791694735 : Int) * (224086209324011423173365755034995614220747512149233339127283162155387513871380644922477669813231521376621337890625 : Int) * (256851688604247993859860462423906697979567216563321343159419572985949706653888186581927862715843018879757785386554318463363035700835116623 : Int) = (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375 : Int) * 37151433103 * 6913641470899464964304756995524687498340222952753353525443397024962127654208897896304871453987824887374110764099487353855659841 := rfl
  have hBridge31 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) = N3.frac (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375) (256851688604247993859860462423906697979567216563321343159419572985949706653888186581927862715843018879757785386554318463363035700835116623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (37151433103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2791694735 : Int) * (2791694735 : Int) * (1380228981606684208609 : Int) = (7793559493426720225 : Int) * 37151433103 * 37151433103 := rfl
  have hBridge36 : (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) = N3.frac (7793559493426720225) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G004082P00LogY ^ 2) = (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogY) := pow_two q11EdgeS000G004082P00LogY
  have hBridge38 : (q11EdgeS000G004082P00LogY ^ 2) = N3.frac (7793559493426720225) (1380228981606684208609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1380228981606684208609 - (7793559493426720225 : Int) * 1) * (1380228981606684208609 : Int) = (1372435422113257488384 : Int) * 1 * 1380228981606684208609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2)) = N3.frac (1372435422113257488384) (1380228981606684208609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (256851688604247993859860462423906697979567216563321343159419572985949706653888186581927862715843018879757785386554318463363035700835116623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380228981606684208609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (255401357577439603903436826486153157542684638710116910990122174259329626381175005390654846653486444037809408594453213941201187535006466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1372435422113257488384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375 : Int) * 1380228981606684208609 * (255401357577439603903436826486153157542684638710116910990122174259329626381175005390654846653486444037809408594453213941201187535006466048 : Int) = (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375 : Int) * 256851688604247993859860462423906697979567216563321343159419572985949706653888186581927862715843018879757785386554318463363035700835116623 * (1372435422113257488384 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))) = N3.frac (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375) (255401357577439603903436826486153157542684638710116910990122174259329626381175005390654846653486444037809408594453213941201187535006466048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (255401357577439603903436826486153157542684638710116910990122174259329626381175005390654846653486444037809408594453213941201187535006466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375 : Int) * (127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024 : Int) = (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375 : Int) * 1 * 255401357577439603903436826486153157542684638710116910990122174259329626381175005390654846653486444037809408594453213941201187535006466048 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2)))) = N3.frac (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375) (127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G004082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G004082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G004082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G004082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278180090817 : Int) * 17179869184 - (19971563919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS000G004082P00LogUp - q11EdgeS000G004082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278180090816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (19971563919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1278180090816 : Int) = (1 : Int) * 1099511627776 * (19971563919 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G004082P00LogUp - q11EdgeS000G004082P00LogDown) / q11EdgeS000G004082P00LogDown) = N3.frac (1) (1278180090816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((19418080683578952102011724735420616727694374616767037520390617217971779313203154443934363803801189921700788410148956040 : Int) * 127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024 - (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375 : Int) * 128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571) * (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) = (4441676959932683931936546447652481964263132872956986880105794613421129643956391825707514910052966776050494284288984991236300351309630090935 : Int) * 128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 * 127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) = N3.frac (4441676959932683931936546447652481964263132872956986880105794613421129643956391825707514910052966776050494284288984991236300351309630090935) (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G004082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4441676959932683931936546447652481964263132872956986880105794613421129643956391825707514910052966776050494284288984991236300351309630090935 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544) * (14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 : Int) = (21617782498133252252122887675027885407533430234244156765867278307018861862097745668844204706259322502702644050014730663588602682042641364187188270363449123 : Int) * 29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) + ((q11EdgeS000G004082P00LogK : Rat) * L2.lo)) = N3.frac (21617782498133252252122887675027885407533430234244156765867278307018861862097745668844204706259322502702644050014730663588602682042641364187188270363449123) (14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((19418080683578952102011724735420616727694374616767037520390617217971779313203154443934363803801189921700788410148956040 : Int) * 127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024 + (625580290755950599152942170560496996968151957431363247128105898643346574359472813610985393972666871563153741077913818359375 : Int) * 128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571) * (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) = (4441676959932972950030875696829290623545931822569586166310127903241302828881565051824868986492855051302509656383647168264678347493712122185 : Int) * 128962818905266961654499290713367139643656790384409252357456067589123130262218521291783501986581835008418914921903456571 * 127700678788719801951718413243076578771342319355058455495061087129664813190587502695327423326743222018904704297226606970600593767503233024 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) = N3.frac (4441676959932972950030875696829290623545931822569586166310127903241302828881565051824868986492855051302509656383647168264678347493712122185) (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278180090816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4441676959932972950030875696829290623545931822569586166310127903241302828881565051824868986492855051302509656383647168264678347493712122185 : Int) * 1278180090816 + (1 : Int) * 29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544) * (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) = (4441676959956051745430796201931597311248811338186693291666351445206098025217067110566259672049258793575206323558181631775402586662120509769 : Int) * 29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 * 1278180090816 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) + ((q11EdgeS000G004082P00LogUp - q11EdgeS000G004082P00LogDown) / q11EdgeS000G004082P00LogDown)) = N3.frac (4441676959956051745430796201931597311248811338186693291666351445206098025217067110566259672049258793575206323558181631775402586662120509769) (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G004082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4441676959956051745430796201931597311248811338186693291666351445206098025217067110566259672049258793575206323558181631775402586662120509769 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544) * (14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 : Int) = (21617782498144394893931038666410247723420582129837803669359689435695755758057310596475892779269930910567192403613397812708855390829514757844117989487569117 : Int) * 29498856800194274250846953459150689696180075771018503219359111126952571847025713122620634788477684286366986692659346210208737160293246828544 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) + ((q11EdgeS000G004082P00LogUp - q11EdgeS000G004082P00LogDown) / q11EdgeS000G004082P00LogDown)) + ((q11EdgeS000G004082P00LogK : Rat) * L2.hi)) = N3.frac (21617782498144394893931038666410247723420582129837803669359689435695755758057310596475892779269930910567192403613397812708855390829514757844117989487569117) (14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689801506060 : Int) * 14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 ≤ (21617782498133252252122887675027885407533430234244156765867278307018861862097745668844204706259322502702644050014730663588602682042641364187188270363449123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2931357299677402920146735596685750736278589414142879483774137244764751848378512743157514623021465238204080107196044802803667386900286311889924363489640448 rfl
  have hInt114 : (21617782498133252252122887675027885407533430234244156765867278307018861862097745668844204706259322502702644050014730663588602682042641364187188270363449123 : Int) * 1099511627776 < ((1689801506060 : Int)+1) * 14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11134793747168163949039166740937220653577785217270820247747045352849809159610280211583312359704481324737941593023751478156767126331585688110075636510359551 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) + ((q11EdgeS000G004082P00LogK : Rat) * L2.lo))) = N3.frac (1689801506060) 1099511627776 := root129_rdn_cert (1689801506060 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689801506062 : Int)-1) * 14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 < (21617782498144394893931038666410247723420582129837803669359689435695755758057310596475892779269930910567192403613397812708855390829514757844117989487569117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116670485036844490570171616346265595156923485852119106801955353289813897466713542995471087556799063593402960202630728571696195024443088481575949976993791 rfl
  have hInt118 : (21617782498144394893931038666410247723420582129837803669359689435695755758057310596475892779269930910567192403613397812708855390829514757844117989487569117 : Int) * 1099511627776 ≤ (1689801506062 : Int) * 14066151046845566869185902337622971389856374631413699731521182597614561007988792954740826982725946562942021700219796280960434513231872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12949480561808722378615730721276705794699451145561580624719227244324747110522079411745355895169147499348618740017165552388738318207428911518424050023006208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) + ((q11EdgeS000G004082P00LogUp - q11EdgeS000G004082P00LogDown) / q11EdgeS000G004082P00LogDown)) + ((q11EdgeS000G004082P00LogK : Rat) * L2.hi))) = N3.frac (1689801506062) 1099511627776 := root129_rup_cert (1689801506062 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G004082P00LogPositive.lo = N3.frac (422450376515) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G004082P00LogPositive.hi = N3.frac (844900753031) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689801506060 : Int) * 274877906944 = (422450376515 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) + ((q11EdgeS000G004082P00LogK : Rat) * L2.lo))) = q11EdgeS000G004082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689801506062 : Int) * 549755813888 = (844900753031 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P00LogY * q11EdgeS000G004082P00LogP6) / ((1 : Rat) - (q11EdgeS000G004082P00LogY ^ 2))))) + ((q11EdgeS000G004082P00LogUp - q11EdgeS000G004082P00LogDown) / q11EdgeS000G004082P00LogDown)) + ((q11EdgeS000G004082P00LogK : Rat) * L2.hi))) = q11EdgeS000G004082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G004082P00LogValue : QI := ⟨((422450376515 : Rat) / 274877906944), ((844900753031 : Rat) / 549755813888)⟩
theorem q11EdgeS000G004082P00LogValue_exact : logI q11EdgeS000G004082P00LogArgument = q11EdgeS000G004082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P00LogArgument q11EdgeS000G004082P00LogK q11EdgeS000G004082P00LogPositive q11EdgeS000G004082P00LogValue q11EdgeS000G004082P00LogK_exact q11EdgeS000G004082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P00LogArgument = N3.frac (11625257175268563959269048953381698212881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (11625257175268563959269048953381698212881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11625257175268563959269048953381698212880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P00LogPositive.lo = N3.frac (422450376515) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G004082P00LogPositive.hi = N3.frac (844900753031) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G004082P00LogValue.lo = N3.frac (422450376515) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G004082P00LogValue.hi = N3.frac (844900753031) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (422450376515 : Int) * 274877906944 = (422450376515 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G004082P00LogPositive.lo = q11EdgeS000G004082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844900753031 : Int) * 549755813888 = (844900753031 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G004082P00LogPositive.hi = q11EdgeS000G004082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P00AtanMagnitude : Rat := ((35939920542656776797 : Rat) / 131731105000000000)
def q11EdgeS000G004082P00AtanReduced : Rat := ((131731105000000000 : Rat) / 35939920542656776797)
def q11EdgeS000G004082P00AtanRatio : Rat := ((131731105000000000 : Rat) / 35939920542656776797)
def q11EdgeS000G004082P00AtanDown : Rat := ((4030055701 : Rat) / 1099511627776)
def q11EdgeS000G004082P00AtanUp : Rat := ((2015027851 : Rat) / 549755813888)
def q11EdgeS000G004082P00AtanIndex : Nat := 0
theorem q11EdgeS000G004082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P00AtanArgument = q11EdgeS000G004082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P00AtanArgument = N3.frac (35939920542656776797) (131731105000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt5 : (0 : Int) * 131731105000000000 ≤ (35939920542656776797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35939920542656776797 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P00AtanMagnitude = N3.frac (35939920542656776797) (131731105000000000) := rfl
  have hInt8 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35939920542656776797 : Int) * 131731105000000000 = (35939920542656776797 : Int) * 131731105000000000 := rfl
  have hBridge11 : q11EdgeS000G004082P00AtanArgument = q11EdgeS000G004082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P00AtanMagnitude = q11EdgeS000G004082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P00AtanMagnitude = N3.frac (35939920542656776797) (131731105000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt5 : (1 : Int) * 131731105000000000 < (35939920542656776797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35808189437656776796 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131731105000000000 * (35939920542656776797 : Int) = (131731105000000000 : Int) * 1 * (35939920542656776797 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P00AtanMagnitude) = N3.frac (131731105000000000) (35939920542656776797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P00AtanReduced = N3.frac (131731105000000000) (35939920542656776797) := rfl
  have hInt14 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131731105000000000 : Int) * 35939920542656776797 = (131731105000000000 : Int) * 35939920542656776797 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P00AtanMagnitude) = q11EdgeS000G004082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P00AtanIndex_exact : atIdx q11EdgeS000G004082P00AtanReduced = q11EdgeS000G004082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P00AtanReduced = N3.frac (131731105000000000) (35939920542656776797) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35939920542656776797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35939920542656776796 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (131731105000000000 : Int) * 8 < (1 : Int) * 35939920542656776797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34886071702656776796 rfl
  have hBridge13 : q11EdgeS000G004082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P00AtanIndex]
theorem q11EdgeS000G004082P00AtanRatio_exact : (q11EdgeS000G004082P00AtanReduced - (q11EdgeS000G004082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P00AtanReduced * ((q11EdgeS000G004082P00AtanIndex : Rat) / 4)) = q11EdgeS000G004082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P00AtanReduced = N3.frac (131731105000000000) (35939920542656776797) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131731105000000000 : Int) * 1 - (0 : Int) * 35939920542656776797) * (35939920542656776797 : Int) = (131731105000000000 : Int) * 35939920542656776797 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P00AtanReduced - ((q11EdgeS000G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (131731105000000000) (35939920542656776797) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131731105000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35939920542656776797 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P00AtanReduced * ((q11EdgeS000G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P00AtanReduced * ((q11EdgeS000G004082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (131731105000000000 : Int) * 1 * (35939920542656776797 : Int) = (131731105000000000 : Int) * 35939920542656776797 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P00AtanReduced - ((q11EdgeS000G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P00AtanReduced * ((q11EdgeS000G004082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (131731105000000000) (35939920542656776797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P00AtanRatio = N3.frac (131731105000000000) (35939920542656776797) := rfl
  have hInt35 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35939920542656776797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (131731105000000000 : Int) * 35939920542656776797 = (131731105000000000 : Int) * 35939920542656776797 := rfl
  have hBridge38 : ((q11EdgeS000G004082P00AtanReduced - ((q11EdgeS000G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P00AtanReduced * ((q11EdgeS000G004082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P00AtanDown_exact : rdn q11EdgeS000G004082P00AtanRatio = q11EdgeS000G004082P00AtanDown := by
  have hBridge1 : q11EdgeS000G004082P00AtanRatio = N3.frac (131731105000000000) (35939920542656776797) := rfl
  have hInt2 : 0 < (35939920542656776797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4030055701 : Int) * 35939920542656776797 ≤ (131731105000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10860215462965630303 rfl
  have hInt4 : (131731105000000000 : Int) * 1099511627776 < ((4030055701 : Int)+1) * 35939920542656776797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25079705079691146493 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P00AtanRatio) = N3.frac (4030055701) 1099511627776 := root129_rdn_cert (4030055701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4030055701 : Int) * 1099511627776 = (4030055701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P00AtanRatio) = q11EdgeS000G004082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P00AtanUp_exact : rup q11EdgeS000G004082P00AtanRatio = q11EdgeS000G004082P00AtanUp := by
  have hBridge1 : q11EdgeS000G004082P00AtanRatio = N3.frac (131731105000000000) (35939920542656776797) := rfl
  have hInt2 : 0 < (35939920542656776797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4030055702 : Int)-1) * 35939920542656776797 < (131731105000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10860215462965630302 rfl
  have hInt4 : (131731105000000000 : Int) * 1099511627776 ≤ (4030055702 : Int) * 35939920542656776797 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25079705079691146494 rfl
  have hBridge5 : (rup q11EdgeS000G004082P00AtanRatio) = N3.frac (4030055702) 1099511627776 := root129_rup_cert (4030055702 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P00AtanUp = N3.frac (2015027851) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4030055702 : Int) * 549755813888 = (2015027851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P00AtanRatio) = q11EdgeS000G004082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P00AtanH0 : Rat := ((1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G004082P00AtanH1 : Rat := ((352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G004082P00AtanH2 : Rat := ((174916180902705593836504757647265929303506229705500830279435155449913292299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G004082P00AtanH3 : Rat := ((144687150249248314702820702397951934188998039662735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G004082P00AtanH4 : Rat := ((13298037843620342458355327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P00AtanP1 : Rat := ((16241348953162601401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082P00AtanP2 : Rat := ((263781415818395928396801805521607162801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082P00AtanP3 : Rat := ((4284166021665853577576694712186879769932464757796077684201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082P00AtanP4 : Rat := ((69580635331157497715266019086551848836880395799150301328805343895308918165601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082P00AtanP5 : Rat := ((1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082P00AtanP6 : Rat := ((18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082P00AtanH6_exact : hsum (-q11EdgeS000G004082P00AtanDown ^ 2) 6 0 = q11EdgeS000G004082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge8 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (-16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P00AtanH5_exact : hsum (-q11EdgeS000G004082P00AtanDown ^ 2) 5 1 = q11EdgeS000G004082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge8 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (-16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16241348953162601401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH6)) = q11EdgeS000G004082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P00AtanDown ^ 2) 5 0 q11EdgeS000G004082P00AtanH6 q11EdgeS000G004082P00AtanH5 q11EdgeS000G004082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e09e6d5793bc9dc : q11EdgeS000G004082P00AtanH4 = N3.frac (13298037843620342458355327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanH4_exact : hsum (-q11EdgeS000G004082P00AtanDown ^ 2) 4 2 = q11EdgeS000G004082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge8 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (-16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P00AtanH4 = N3.frac (13298037843620342458355327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e09e6d5793bc9dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16241348953162601401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16241348953162601401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH5) = N3.frac (-16241348953162601401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16241348953162601401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298037843620342458355327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH5)) = N3.frac (13298037843620342458355327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298037843620342458355327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298037843620342458355327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH5)) = q11EdgeS000G004082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P00AtanDown ^ 2) 4 1 q11EdgeS000G004082P00AtanH5 q11EdgeS000G004082P00AtanH4 q11EdgeS000G004082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_02c7f6cd0bc9c4dc : q11EdgeS000G004082P00AtanH3 = N3.frac (144687150249248314702820702397951934188998039662735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanH3_exact : hsum (-q11EdgeS000G004082P00AtanDown ^ 2) 3 3 = q11EdgeS000G004082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge8 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (-16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P00AtanH3 = N3.frac (144687150249248314702820702397951934188998039662735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02c7f6cd0bc9c4dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P00AtanH4 = N3.frac (13298037843620342458355327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e09e6d5793bc9dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16241348953162601401 : Int) * (13298037843620342458355327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-215978073010599906299434422869250991326013127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH4) = N3.frac (-215978073010599906299434422869250991326013127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-215978073010599906299434422869250991326013127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687150249248314702820702397951934188998039662735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH4)) = N3.frac (144687150249248314702820702397951934188998039662735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687150249248314702820702397951934188998039662735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687150249248314702820702397951934188998039662735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH4)) = q11EdgeS000G004082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P00AtanDown ^ 2) 3 2 q11EdgeS000G004082P00AtanH4 q11EdgeS000G004082P00AtanH3 q11EdgeS000G004082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_87b6372927106510 : q11EdgeS000G004082P00AtanH2 = N3.frac (174916180902705593836504757647265929303506229705500830279435155449913292299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanH2_exact : hsum (-q11EdgeS000G004082P00AtanDown ^ 2) 2 4 = q11EdgeS000G004082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge8 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (-16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P00AtanH2 = N3.frac (174916180902705593836504757647265929303506229705500830279435155449913292299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87b6372927106510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P00AtanH3 = N3.frac (144687150249248314702820702397951934188998039662735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02c7f6cd0bc9c4dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16241348953162601401 : Int) * (144687150249248314702820702397951934188998039662735 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-335702070890958448338985256600752682935217037089314920771695611213105 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH3) = N3.frac (-335702070890958448338985256600752682935217037089314920771695611213105) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-335702070890958448338985256600752682935217037089314920771695611213105 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174916180902705593836504757647265929303506229705500830279435155449913292299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH3)) = N3.frac (174916180902705593836504757647265929303506229705500830279435155449913292299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174916180902705593836504757647265929303506229705500830279435155449913292299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174916180902705593836504757647265929303506229705500830279435155449913292299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH3)) = q11EdgeS000G004082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P00AtanDown ^ 2) 2 3 q11EdgeS000G004082P00AtanH3 q11EdgeS000G004082P00AtanH2 q11EdgeS000G004082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c2e59e530bac2415 : q11EdgeS000G004082P00AtanH1 = N3.frac (352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanH1_exact : hsum (-q11EdgeS000G004082P00AtanDown ^ 2) 1 5 = q11EdgeS000G004082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge8 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (-16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P00AtanH1 = N3.frac (352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2e59e530bac2415
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P00AtanH2 = N3.frac (174916180902705593836504757647265929303506229705500830279435155449913292299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87b6372927106510
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16241348953162601401 : Int) * (174916180902705593836504757647265929303506229705500830279435155449913292299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2840874731595357707396109173042293882742683826980730475361877111807940871585955299603339910899 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH2) = N3.frac (-2840874731595357707396109173042293882742683826980730475361877111807940871585955299603339910899) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2840874731595357707396109173042293882742683826980730475361877111807940871585955299603339910899 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH2)) = N3.frac (352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH2)) = q11EdgeS000G004082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P00AtanDown ^ 2) 1 4 q11EdgeS000G004082P00AtanH2 q11EdgeS000G004082P00AtanH1 q11EdgeS000G004082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bce638122ab6419f : q11EdgeS000G004082P00AtanH0 = N3.frac (1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanH0_exact : hsum (-q11EdgeS000G004082P00AtanDown ^ 2) 0 6 = q11EdgeS000G004082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge8 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (-16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P00AtanH0 = N3.frac (1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bce638122ab6419f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P00AtanH1 = N3.frac (352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2e59e530bac2415
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16241348953162601401 : Int) * (352435020052218568237471185408803056615563503505020726310786503413554446812934104798489141004624141 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5724020143982940476592765524860559315990984165895053147585376710454434887620676745268496956598236817599512805805021541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH1) = N3.frac (-5724020143982940476592765524860559315990984165895053147585376710454434887620676745268496956598236817599512805805021541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5724020143982940476592765524860559315990984165895053147585376710454434887620676745268496956598236817599512805805021541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH1)) = N3.frac (1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P00AtanDown ^ 2)) * q11EdgeS000G004082P00AtanH1)) = q11EdgeS000G004082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P00AtanDown ^ 2) 0 5 q11EdgeS000G004082P00AtanH1 q11EdgeS000G004082P00AtanH0 q11EdgeS000G004082P00AtanH1_exact hBridge33
theorem q11EdgeS000G004082P00AtanP0_exact : (q11EdgeS000G004082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3bd85239930e2cfa : q11EdgeS000G004082P00AtanP1 = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanP1_exact : (q11EdgeS000G004082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P00AtanP1 = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3bd85239930e2cfa
  have hBridge2 : q11EdgeS000G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge10 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16241348953162601401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P00AtanP0 * (q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16241348953162601401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16241348953162601401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P00AtanP0 * (q11EdgeS000G004082P00AtanDown ^ 2)) = q11EdgeS000G004082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00AtanDown ^ 2) 0 q11EdgeS000G004082P00AtanP0 q11EdgeS000G004082P00AtanP1 q11EdgeS000G004082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af43f721c94ce990 : q11EdgeS000G004082P00AtanP2 = N3.frac (263781415818395928396801805521607162801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanP2_exact : (q11EdgeS000G004082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P00AtanP2 = N3.frac (263781415818395928396801805521607162801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af43f721c94ce990
  have hBridge2 : q11EdgeS000G004082P00AtanP1 = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3bd85239930e2cfa
  have hBridge3 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge10 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16241348953162601401 : Int) * (16241348953162601401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (263781415818395928396801805521607162801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P00AtanP1 * (q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (263781415818395928396801805521607162801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263781415818395928396801805521607162801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (263781415818395928396801805521607162801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P00AtanP1 * (q11EdgeS000G004082P00AtanDown ^ 2)) = q11EdgeS000G004082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00AtanDown ^ 2) 1 q11EdgeS000G004082P00AtanP1 q11EdgeS000G004082P00AtanP2 q11EdgeS000G004082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_104fb8131bfa2a1e : q11EdgeS000G004082P00AtanP3 = N3.frac (4284166021665853577576694712186879769932464757796077684201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanP3_exact : (q11EdgeS000G004082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P00AtanP3 = N3.frac (4284166021665853577576694712186879769932464757796077684201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_104fb8131bfa2a1e
  have hBridge2 : q11EdgeS000G004082P00AtanP2 = N3.frac (263781415818395928396801805521607162801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af43f721c94ce990
  have hBridge3 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge10 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263781415818395928396801805521607162801 : Int) * (16241348953162601401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4284166021665853577576694712186879769932464757796077684201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P00AtanP2 * (q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (4284166021665853577576694712186879769932464757796077684201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4284166021665853577576694712186879769932464757796077684201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4284166021665853577576694712186879769932464757796077684201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P00AtanP2 * (q11EdgeS000G004082P00AtanDown ^ 2)) = q11EdgeS000G004082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00AtanDown ^ 2) 2 q11EdgeS000G004082P00AtanP2 q11EdgeS000G004082P00AtanP3 q11EdgeS000G004082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_43c24dd86dc8d885 : q11EdgeS000G004082P00AtanP4 = N3.frac (69580635331157497715266019086551848836880395799150301328805343895308918165601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanP4_exact : (q11EdgeS000G004082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P00AtanP4 = N3.frac (69580635331157497715266019086551848836880395799150301328805343895308918165601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43c24dd86dc8d885
  have hBridge2 : q11EdgeS000G004082P00AtanP3 = N3.frac (4284166021665853577576694712186879769932464757796077684201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_104fb8131bfa2a1e
  have hBridge3 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge10 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4284166021665853577576694712186879769932464757796077684201 : Int) * (16241348953162601401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (69580635331157497715266019086551848836880395799150301328805343895308918165601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P00AtanP3 * (q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (69580635331157497715266019086551848836880395799150301328805343895308918165601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69580635331157497715266019086551848836880395799150301328805343895308918165601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (69580635331157497715266019086551848836880395799150301328805343895308918165601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P00AtanP3 * (q11EdgeS000G004082P00AtanDown ^ 2)) = q11EdgeS000G004082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00AtanDown ^ 2) 3 q11EdgeS000G004082P00AtanP3 q11EdgeS000G004082P00AtanP4 q11EdgeS000G004082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c34f98a1f2961041 : q11EdgeS000G004082P00AtanP5 = N3.frac (1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanP5_exact : (q11EdgeS000G004082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P00AtanP5 = N3.frac (1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c34f98a1f2961041
  have hBridge2 : q11EdgeS000G004082P00AtanP4 = N3.frac (69580635331157497715266019086551848836880395799150301328805343895308918165601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43c24dd86dc8d885
  have hBridge3 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge10 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69580635331157497715266019086551848836880395799150301328805343895308918165601 : Int) * (16241348953162601401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P00AtanP4 * (q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P00AtanP4 * (q11EdgeS000G004082P00AtanDown ^ 2)) = q11EdgeS000G004082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00AtanDown ^ 2) 4 q11EdgeS000G004082P00AtanP4 q11EdgeS000G004082P00AtanP5 q11EdgeS000G004082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4d256bf3f1b9c6eb : q11EdgeS000G004082P00AtanP6 = N3.frac (18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanP6_exact : (q11EdgeS000G004082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P00AtanP6 = N3.frac (18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4d256bf3f1b9c6eb
  have hBridge2 : q11EdgeS000G004082P00AtanP5 = N3.frac (1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c34f98a1f2961041
  have hBridge3 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4030055701 : Int) * (4030055701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16241348953162601401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P00AtanDown ^ 2) = (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanDown) := pow_two q11EdgeS000G004082P00AtanDown
  have hBridge10 : (q11EdgeS000G004082P00AtanDown ^ 2) = N3.frac (16241348953162601401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1130083378796083542583251959288003440278247754978772317602603534420516350234110509387274072607001 : Int) * (16241348953162601401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P00AtanP5 * (q11EdgeS000G004082P00AtanDown ^ 2)) = N3.frac (18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P00AtanP5 * (q11EdgeS000G004082P00AtanDown ^ 2)) = q11EdgeS000G004082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P00AtanDown ^ 2) 5 q11EdgeS000G004082P00AtanP5 q11EdgeS000G004082P00AtanP6 q11EdgeS000G004082P00AtanP5_exact hBridge19
def q11EdgeS000G004082P00AtanSeries : QI := ⟨((80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Rat) / (6435 * 2 ^ 520)), ((80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G004082P00AtanShifted : QI := ⟨((80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Rat) / (6435 * 2 ^ 520)), ((80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G004082P00AtanPositive : QI := ⟨((660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401 : Rat) / (122737884521484375 * 2 ^ 520)), ((660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G004082P00AtanValue : QI := ⟨((1723078788523 : Rat) / 1099511627776), ((1723078788525 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0eacb7700d8a26bc : q11EdgeS000G004082P00AtanSeries.lo = N3.frac (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_549bf57c077836f5 : q11EdgeS000G004082P00AtanSeries.hi = N3.frac (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanSeries_exact : atser q11EdgeS000G004082P00AtanRatio = q11EdgeS000G004082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P00AtanRatio q11EdgeS000G004082P00AtanDown q11EdgeS000G004082P00AtanUp q11EdgeS000G004082P00AtanH0 q11EdgeS000G004082P00AtanP6 q11EdgeS000G004082P00AtanSeries
    q11EdgeS000G004082P00AtanDown_exact q11EdgeS000G004082P00AtanUp_exact q11EdgeS000G004082P00AtanH0_exact q11EdgeS000G004082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P00AtanDown = N3.frac (4030055701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P00AtanUp = N3.frac (2015027851) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082P00AtanH0 = N3.frac (1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bce638122ab6419f
  have hBridge7 : q11EdgeS000G004082P00AtanP6 = N3.frac (18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4d256bf3f1b9c6eb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4030055701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4030055701 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (4030055701 : Int) * (1278207965632875768939203397375966017233888376466299743798028796110910118463448770664929181376711628323954470613704204199579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (5151249298962383065638195373993580288135696101975645516868085342328939951212207078339639408168479726359945789161195596862181490749879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanH0) = N3.frac (5151249298962383065638195373993580288135696101975645516868085342328939951212207078339639408168479726359945789161195596862181490749879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4030055701 : Int) * (18354078501196226985474087001654493227939741525881147232505081487936952982538479708214773477474956087596827085008401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (73967958700347389882499888508787686865524447820843756452777476161929880095848153599963764385321541865544248383449318082944101 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanP6) = N3.frac (73967958700347389882499888508787686865524447820843756452777476161929880095848153599963764385321541865544248383449318082944101) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (73967958700347389882499888508787686865524447820843756452777476161929880095848153599963764385321541865544248383449318082944101 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (73967958700347389882499888508787686865524447820843756452777476161929880095848153599963764385321541865544248383449318082944101 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanP6) / (13 : Rat)) = N3.frac (73967958700347389882499888508787686865524447820843756452777476161929880095848153599963764385321541865544248383449318082944101) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((5151249298962383065638195373993580288135696101975645516868085342328939951212207078339639408168479726359945789161195596862181490749879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (73967958700347389882499888508787686865524447820843756452777476161929880095848153599963764385321541865544248383449318082944101 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanH0) - ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanP6) / (13 : Rat))) = N3.frac (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((5151249298962383065638195373993580288135696101975645516868085342328939951212207078339639408168479726359945789161195596862181490749879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (73967958700347389882499888508787686865524447820843756452777476161929880095848153599963764385321541865544248383449318082944101 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (80957217650235977740890242715905289878323179742722630345895132276234694397325553195952947608034971938419350106241748294941723260093112350883170820613580515147 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanH0) + ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanP6) / (13 : Rat))) = N3.frac (80957217650235977740890242715905289878323179742722630345895132276234694397325553195952947608034971938419350106241748294941723260093112350883170820613580515147) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2015027851 : Int) * 1099511627776 - (4030055701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082P00AtanUp - q11EdgeS000G004082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((80957217650235977740890242715905289878323179742722630345895132276234694397325553195952947608034971938419350106241748294941723260093112350883170820613580515147 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanH0) + ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P00AtanUp - q11EdgeS000G004082P00AtanDown)) = N3.frac (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P00AtanSeries.lo = N3.frac (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eacb7700d8a26bc
  have hBridge52 : q11EdgeS000G004082P00AtanSeries.hi = N3.frac (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_549bf57c077836f5
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanH0) - ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanP6) / (13 : Rat))) = q11EdgeS000G004082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanH0) + ((q11EdgeS000G004082P00AtanDown * q11EdgeS000G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P00AtanUp - q11EdgeS000G004082P00AtanDown)) = q11EdgeS000G004082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a965394d6f856202 : q11EdgeS000G004082P00AtanShifted.lo = N3.frac (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88f7492d0c9f7366 : q11EdgeS000G004082P00AtanShifted.hi = N3.frac (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanShifted_exact : atanS q11EdgeS000G004082P00AtanReduced = q11EdgeS000G004082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P00AtanReduced q11EdgeS000G004082P00AtanRatio q11EdgeS000G004082P00AtanIndex q11EdgeS000G004082P00AtanSeries q11EdgeS000G004082P00AtanShifted
    q11EdgeS000G004082P00AtanIndex_exact q11EdgeS000G004082P00AtanRatio_exact q11EdgeS000G004082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P00AtanSeries.lo = N3.frac (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eacb7700d8a26bc
  have hBridge5 : q11EdgeS000G004082P00AtanSeries.hi = N3.frac (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_549bf57c077836f5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P00AtanSeries.lo) = N3.frac (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P00AtanSeries.hi) = N3.frac (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P00AtanShifted.lo = N3.frac (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a965394d6f856202
  have hBridge17 : q11EdgeS000G004082P00AtanShifted.hi = N3.frac (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88f7492d0c9f7366
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P00AtanSeries.lo) = q11EdgeS000G004082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P00AtanSeries.hi) = q11EdgeS000G004082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6dc815fcef4acbe6 : q11EdgeS000G004082P00AtanPositive.lo = N3.frac (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_353b0126bea83655 : q11EdgeS000G004082P00AtanPositive.hi = N3.frac (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P00AtanPositive_exact : atanP q11EdgeS000G004082P00AtanMagnitude = q11EdgeS000G004082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P00AtanMagnitude q11EdgeS000G004082P00AtanReduced q11EdgeS000G004082P00AtanShifted q11EdgeS000G004082P00AtanPositive
    q11EdgeS000G004082P00AtanReduced_exact q11EdgeS000G004082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P00AtanMagnitude = N3.frac (35939920542656776797) (131731105000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt7 : (1 : Int) * 131731105000000000 < (35939920542656776797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35808189437656776796 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P00AtanShifted.lo = N3.frac (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a965394d6f856202
  have hBridge24 : q11EdgeS000G004082P00AtanShifted.hi = N3.frac (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88f7492d0c9f7366
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (80957217670324429662173652724845868052042204920214859393944221632013369432514820335258139373509141711632920940655234596707974878425320074379390936559557797707 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P00AtanShifted.hi) = N3.frac (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (80957217650235977740890242715832061599209835826738955456271432466237825193982917877064697906634661357124460434177784168200254933646223544983555995711465855157 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P00AtanShifted.lo) = N3.frac (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P00AtanPositive.lo = N3.frac (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dc815fcef4acbe6
  have hBridge46 : q11EdgeS000G004082P00AtanPositive.hi = N3.frac (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_353b0126bea83655
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P00AtanShifted.hi) = q11EdgeS000G004082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P00AtanShifted.lo) = q11EdgeS000G004082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P00AtanValue_exact : atanI q11EdgeS000G004082P00AtanArgument = q11EdgeS000G004082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P00AtanArgument q11EdgeS000G004082P00AtanMagnitude q11EdgeS000G004082P00AtanPositive q11EdgeS000G004082P00AtanValue
    q11EdgeS000G004082P00AtanMagnitude_exact q11EdgeS000G004082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P00AtanArgument = N3.frac (35939920542656776797) (131731105000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt7 : (0 : Int) * 131731105000000000 ≤ (35939920542656776797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35939920542656776797 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P00AtanPositive.lo = N3.frac (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dc815fcef4acbe6
  have hBridge10 : q11EdgeS000G004082P00AtanPositive.hi = N3.frac (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_353b0126bea83655
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1723078788523 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 409903751474024456076381810504786692751238219462870476910585820270514400847388958313825917739062150528604226768102686264942405092157275213175836844092089188587535535676850176 rfl
  have hInt13 : (660209377285901939612247303418437302309766698533666703926848773570214866814303189573316325941192100532377804206822698923018453527586972853021176778266265139220208936229562401 : Int) * 1099511627776 < ((1723078788523 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11381619762209002594315703476925318139043611862871961495913778803458018749892656899650943143281714496714889479114294873943855825298174872787544656660602011412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P00AtanPositive.lo) = N3.frac (1723078788523) 1099511627776 := root129_rdn_cert (1723078788523 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1723078788525 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 409903753790065277508755016695642990708911638030231766451758045426067513070734251221418514741141700390370104992123208896526419432284780871275497958267157603696921888300204031 rfl
  have hInt17 : (660209377286285096427427525784128773223512649198162130435189510523126834473531806924044186724383481454562369535909357411896798527935818236342329177764127639408746241682544607 : Int) * 1099511627776 ≤ (1723078788525 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11381617446168181161942497286069020181370193295510671954741553647904906526547363992058346141202164634949011255093772242359841485170669214687883542485533596303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G004082P00AtanPositive.hi) = N3.frac (1723078788525) 1099511627776 := root129_rup_cert (1723078788525 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P00AtanValue.lo = N3.frac (1723078788523) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G004082P00AtanValue.hi = N3.frac (1723078788525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723078788523 : Int) * 1099511627776 = (1723078788523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P00AtanPositive.lo) = q11EdgeS000G004082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723078788525 : Int) * 1099511627776 = (1723078788525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P00AtanPositive.hi) = q11EdgeS000G004082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P00 : EV := ⟨⟨((-535416313867 : Rat) / 1099511627776), ((-66927039233 : Rat) / 137438953472)⟩, ⟨((422450376515 : Rat) / 549755813888), ((844900753031 : Rat) / 1099511627776)⟩, ⟨((1723078788523 : Rat) / 1099511627776), ((1723078788525 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G004082P00AtU_exact : edge q11EdgeS000G004082P00U q11EdgeS000G004082Y = q11EdgeS000G004082P00 := by
  refine q11Edge082_exact q11EdgeS000G004082P00U q11EdgeS000G004082Y q11EdgeS000G004082P00LogArgument q11EdgeS000G004082P00AtanArgument q11EdgeS000G004082P00LogValue q11EdgeS000G004082P00AtanValue q11EdgeS000G004082P00
    q11EdgeS000G004082P00LogArgument_exact q11EdgeS000G004082P00AtanArgument_exact q11EdgeS000G004082P00LogValue_exact q11EdgeS000G004082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P00U = N3.frac (107819761627970330391) (50000595632258045000) := rfl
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
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (107819761627970330391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107819761627970330391 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P00LogValue.lo = N3.frac (422450376515) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G004082P00LogValue.hi = N3.frac (844900753031) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (422450376515 : Int) * (549755813888 : Int) = (422450376515 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.lo) = N3.frac (422450376515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844900753031 : Int) * (1099511627776 : Int) = (844900753031 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.hi) = N3.frac (844900753031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P00AtanValue.lo = N3.frac (1723078788523) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G004082P00AtanValue.hi = N3.frac (1723078788525) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((422450376515 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127305437373 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127305437373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (107819761627970330391 : Int) * (-127305437373 : Int) * (27488118146696799476210728960000 : Int) = (-13726041911501365420693569102843 : Int) * 50000595632258045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.lo) - (1 : Rat))) = N3.frac (-13726041911501365420693569102843) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (1723078788523 : Int) * (171800738416854996726317056 : Int) = (2127966307633088511703125 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P00AtanValue.lo) = N3.frac (2127966307633088511703125) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13726041911501365420693569102843 : Int) * 171800738416854996726317056 + (2127966307633088511703125 : Int) * 27488118146696799476210728960000) * (27488118146696799476210728960000 : Int) = (-13385567302280071258821069102843 : Int) * 27488118146696799476210728960000 * 171800738416854996726317056 := rfl
  have hBridge57 : ((q11EdgeS000G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P00AtanValue.lo)) = N3.frac (-13385567302280071258821069102843) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844900753031 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254610874745 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254610874745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995247258678719790484291584000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (107819761627970330391 : Int) * (-254610874745 : Int) * (10995247258678719790484291584000 : Int) = (-5490416764578982215951833575059 : Int) * 50000595632258045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5490416764578982215951833575059) (10995247258678719790484291584000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (1723078788525 : Int) * (171800738416854996726317056 : Int) = (2127966307635558469921875 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P00AtanValue.hi) = N3.frac (2127966307635558469921875) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995247258678719790484291584000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995247258678719790484291584000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5490416764578982215951833575059 : Int) * 171800738416854996726317056 + (2127966307635558469921875 : Int) * 10995247258678719790484291584000) * (10995247258678719790484291584000 : Int) = (-5354226920890306473876833575059 : Int) * 10995247258678719790484291584000 * 171800738416854996726317056 := rfl
  have hBridge77 : ((q11EdgeS000G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P00AtanValue.hi)) = N3.frac (-5354226920890306473876833575059) (10995247258678719790484291584000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27488118146696799476210728960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-535416313867 : Int) * 27488118146696799476210728960000 ≤ (-13385567302280071258821069102843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9829751607577768688739608952832 rfl
  have hInt80 : (-13385567302280071258821069102843 : Int) * 1099511627776 < ((-535416313867 : Int)+1) * 27488118146696799476210728960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17658366539119030787471120007167 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P00AtanValue.lo))) = N3.frac (-535416313867) 1099511627776 := root129_rdn_cert (-535416313867 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995247258678719790484291584000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-535416313864 : Int)-1) * 10995247258678719790484291584000 < (-5354226920890306473876833575059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5825030306496397641351446921215 rfl
  have hInt84 : (-5354226920890306473876833575059 : Int) * 1099511627776 ≤ (-535416313864 : Int) * 10995247258678719790484291584000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5170216952182322149132844662784 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P00AtanValue.hi))) = N3.frac (-535416313864) 1099511627776 := root129_rup_cert (-535416313864 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P00.g.lo = N3.frac (-535416313867) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-535416313867 : Int) * 1099511627776 = (-535416313867 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P00AtanValue.lo))) = q11EdgeS000G004082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P00.g.hi = N3.frac (-66927039233) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-535416313864 : Int) * 137438953472 = (-66927039233 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P00AtanValue.hi))) = q11EdgeS000G004082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P00.l.lo = N3.frac (422450376515) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (422450376515 : Int) * 549755813888 = (422450376515 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.lo) = q11EdgeS000G004082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P00.l.hi = N3.frac (844900753031) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844900753031 : Int) * 1099511627776 = (844900753031 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P00LogValue.hi) = q11EdgeS000G004082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P00.a.lo = N3.frac (1723078788523) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1723078788523 : Int) * 1099511627776 = (1723078788523 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G004082P00AtanValue.lo = q11EdgeS000G004082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P00.a.hi = N3.frac (1723078788525) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1723078788525 : Int) * 1099511627776 = (1723078788525 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G004082P00AtanValue.hi = q11EdgeS000G004082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P00_exact : edge (q11EdgeS000G004082X - pinnedEdge 0) q11EdgeS000G004082Y = q11EdgeS000G004082P00 := by
  rw [q11EdgeS000G004082P00U_exact]
  exact q11EdgeS000G004082P00AtU_exact

end Li2Lean.P0.Q11Data
end
