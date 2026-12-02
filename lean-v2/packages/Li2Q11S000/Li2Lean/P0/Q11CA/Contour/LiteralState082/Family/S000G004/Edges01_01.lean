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
def q11EdgeS000G004082P01U : Rat := ((50784843586969037383 : Rat) / 25000297816129022500)
def q11EdgeS000G004082P01LogArgument : Rat := ((2579139382591965335552472584325651488689 : Rat) / 625014890895145571705946366805506250000)
def q11EdgeS000G004082P01AtanArgument : Rat := ((50784843586969037383 : Rat) / 197596657500000000)
theorem q11EdgeS000G004082P01U_exact : q11EdgeS000G004082X - pinnedEdge 1 = q11EdgeS000G004082P01U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (12 : Int) * 50000595632258045000) * (25000297816129022500 : Int) = (50784843586969037383 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 1) = N3.frac (50784843586969037383) (25000297816129022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P01U = N3.frac (50784843586969037383) (25000297816129022500) := rfl
  have hInt9 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50784843586969037383 : Int) * 25000297816129022500 = (50784843586969037383 : Int) * 25000297816129022500 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 1) = q11EdgeS000G004082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P01LogArgument_exact : q11EdgeS000G004082P01U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P01LogArgument := by
  have hBridge1 : q11EdgeS000G004082P01U = N3.frac (50784843586969037383) (25000297816129022500) := rfl
  have hInt2 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50784843586969037383 : Int) * (50784843586969037383 : Int) * (625014890895145571705946366805506250000 : Int) = (2579100338152910163246222584325651488689 : Int) * 25000297816129022500 * 25000297816129022500 := rfl
  have hBridge6 : (q11EdgeS000G004082P01U * q11EdgeS000G004082P01U) = N3.frac (2579100338152910163246222584325651488689) (625014890895145571705946366805506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01U ^ 2) = (q11EdgeS000G004082P01U * q11EdgeS000G004082P01U) := pow_two q11EdgeS000G004082P01U
  have hBridge8 : (q11EdgeS000G004082P01U ^ 2) = N3.frac (2579100338152910163246222584325651488689) (625014890895145571705946366805506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt10 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79038663000000 : Int) * (79038663000000 : Int) * (100002382543223291472951418688881 : Int) = (6247110248827569000000000000 : Int) * 10000119126451609 * 10000119126451609 := rfl
  have hBridge14 : (q11EdgeS000G004082Y * q11EdgeS000G004082Y) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G004082Y ^ 2) = (q11EdgeS000G004082Y * q11EdgeS000G004082Y) := pow_two q11EdgeS000G004082Y
  have hBridge16 : (q11EdgeS000G004082Y ^ 2) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := hBridge15.trans hBridge14
  have hInt17 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2579100338152910163246222584325651488689 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 625014890895145571705946366805506250000) * (625014890895145571705946366805506250000 : Int) = (2579139382591965335552472584325651488689 : Int) * 625014890895145571705946366805506250000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P01U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (2579139382591965335552472584325651488689) (625014890895145571705946366805506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P01LogArgument = N3.frac (2579139382591965335552472584325651488689) (625014890895145571705946366805506250000) := rfl
  have hInt23 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2579139382591965335552472584325651488689 : Int) * 625014890895145571705946366805506250000 = (2579139382591965335552472584325651488689 : Int) * 625014890895145571705946366805506250000 := rfl
  have hBridge26 : ((q11EdgeS000G004082P01U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P01AtanArgument_exact : q11EdgeS000G004082P01U / q11EdgeS000G004082Y = q11EdgeS000G004082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P01U = N3.frac (50784843586969037383) (25000297816129022500) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50784843586969037383 : Int) * 10000119126451609 * (197596657500000000 : Int) = (50784843586969037383 : Int) * 25000297816129022500 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P01U / q11EdgeS000G004082Y) = N3.frac (50784843586969037383) (197596657500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P01AtanArgument = N3.frac (50784843586969037383) (197596657500000000) := rfl
  have hInt10 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50784843586969037383 : Int) * 197596657500000000 = (50784843586969037383 : Int) * 197596657500000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P01U / q11EdgeS000G004082Y) = q11EdgeS000G004082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P01LogK : Int := 2
def q11EdgeS000G004082P01LogDown : Rat := ((1134290471365 : Rat) / 1099511627776)
def q11EdgeS000G004082P01LogUp : Rat := ((567145235683 : Rat) / 549755813888)
def q11EdgeS000G004082P01LogY : Rat := ((34778843589 : Rat) / 2233802099141)
theorem q11EdgeS000G004082P01LogK_exact : logRed q11EdgeS000G004082P01LogArgument = q11EdgeS000G004082P01LogK := by
  have hBridge1 : q11EdgeS000G004082P01LogArgument = N3.frac (2579139382591965335552472584325651488689) (625014890895145571705946366805506250000) := rfl
  have hInt2 : (625014890895145571705946366805506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-135793889791664963079001121995007173791 : Int) * 2579139382591965335552472584325651488689 + (560356839779345438409485957425779178111 : Int) * 625014890895145571705946366805506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P01LogArgument.num = (2579139382591965335552472584325651488689 : Int) ∧ q11EdgeS000G004082P01LogArgument.den = (625014890895145571705946366805506250000 : Nat) := N3.canonical hInt2 (-135793889791664963079001121995007173791) (560356839779345438409485957425779178111) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2579139382591965335552472584325651488689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2579139382591965335552472584325651488689 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2579139382591965335552472584325651488689 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 625014890895145571705946366805506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (625014890895145571705946366805506250000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 625014890895145571705946366805506250000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2579139382591965335552472584325651488689 : Int) * 1 * (2500059563580582286823785467222025000000 : Int) = (2579139382591965335552472584325651488689 : Int) * 625014890895145571705946366805506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P01LogArgument / pow2z (2 : Int)) = N3.frac (2579139382591965335552472584325651488689) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2579139382591965335552472584325651488689 : Int) * 3 ≤ (4 : Int) * 2500059563580582286823785467222025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2262820106546433140637724115911145533933 rfl
  have hBridge42 : (q11EdgeS000G004082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt45 : (2 : Int) * 2500059563580582286823785467222025000000 ≤ (2579139382591965335552472584325651488689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2737299020614731433009846818532904466067 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2579139382591965335552472584325651488689 : Int) - (Nat.log2 625014890895145571705946366805506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G004082P01LogDown_exact : rdn (q11EdgeS000G004082P01LogArgument / pow2z q11EdgeS000G004082P01LogK) = q11EdgeS000G004082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogArgument = N3.frac (2579139382591965335552472584325651488689) (625014890895145571705946366805506250000) := rfl
  have hInt10 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2579139382591965335552472584325651488689 : Int) * 1 * (2500059563580582286823785467222025000000 : Int) = (2579139382591965335552472584325651488689 : Int) * 625014890895145571705946366805506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P01LogArgument / pow2z q11EdgeS000G004082P01LogK) = N3.frac (2579139382591965335552472584325651488689) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2500059563580582286823785467222025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134290471365 : Int) * 2500059563580582286823785467222025000000 ≤ (2579139382591965335552472584325651488689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 484574829743929144602997240305917225664 rfl
  have hInt18 : (2579139382591965335552472584325651488689 : Int) * 1099511627776 < ((1134290471365 : Int)+1) * 2500059563580582286823785467222025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2015484733836653142220788226916107774335 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P01LogArgument / pow2z q11EdgeS000G004082P01LogK)) = N3.frac (1134290471365) 1099511627776 := root129_rdn_cert (1134290471365 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P01LogDown = N3.frac (1134290471365) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134290471365 : Int) * 1099511627776 = (1134290471365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P01LogArgument / pow2z q11EdgeS000G004082P01LogK)) = q11EdgeS000G004082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P01LogUp_exact : rup (q11EdgeS000G004082P01LogArgument / pow2z q11EdgeS000G004082P01LogK) = q11EdgeS000G004082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogArgument = N3.frac (2579139382591965335552472584325651488689) (625014890895145571705946366805506250000) := rfl
  have hInt10 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2579139382591965335552472584325651488689 : Int) * 1 * (2500059563580582286823785467222025000000 : Int) = (2579139382591965335552472584325651488689 : Int) * 625014890895145571705946366805506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P01LogArgument / pow2z q11EdgeS000G004082P01LogK) = N3.frac (2579139382591965335552472584325651488689) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2500059563580582286823785467222025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134290471366 : Int)-1) * 2500059563580582286823785467222025000000 < (2579139382591965335552472584325651488689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484574829743929144602997240305917225663 rfl
  have hInt18 : (2579139382591965335552472584325651488689 : Int) * 1099511627776 ≤ (1134290471366 : Int) * 2500059563580582286823785467222025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2015484733836653142220788226916107774336 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P01LogArgument / pow2z q11EdgeS000G004082P01LogK)) = N3.frac (1134290471366) 1099511627776 := root129_rup_cert (1134290471366 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P01LogUp = N3.frac (567145235683) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134290471366 : Int) * 549755813888 = (567145235683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P01LogArgument / pow2z q11EdgeS000G004082P01LogK)) = q11EdgeS000G004082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P01LogY_exact : logCoordinate q11EdgeS000G004082P01LogDown = q11EdgeS000G004082P01LogY := by
  have hBridge1 : q11EdgeS000G004082P01LogDown = N3.frac (1134290471365) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134290471365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34778843589 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P01LogDown - (1 : Rat)) = N3.frac (34778843589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134290471365 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233802099141 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P01LogDown + (1 : Rat)) = N3.frac (2233802099141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34778843589 : Int) * 1099511627776 * (2233802099141 : Int) = (34778843589 : Int) * 1099511627776 * (2233802099141 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P01LogDown - (1 : Rat)) / (q11EdgeS000G004082P01LogDown + (1 : Rat))) = N3.frac (34778843589) (2233802099141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P01LogDown = ((q11EdgeS000G004082P01LogDown - (1 : Rat)) / (q11EdgeS000G004082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P01LogDown = N3.frac (34778843589) (2233802099141) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt23 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34778843589 : Int) * 2233802099141 = (34778843589 : Int) * 2233802099141 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P01LogDown = q11EdgeS000G004082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P01LogH0 : Rat := ((170155006524301886637519155819063660770152086417195444090321808388713532311902082473265912682439885050530737661410517264433396 : Rat) / 170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055)
def q11EdgeS000G004082P01LogH1 : Rat := ((34102280209285812023639032422821832248605999845930736922682058214524122728765977153398757699385611063 : Rat) / 102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965)
def q11EdgeS000G004082P01LogH2 : Rat := ((1366897840984771068864908028626220357455172498637606531072778220979385472416 : Rat) / 6833305821186714743779674577682324296062275868521627396516377516772145286255)
def q11EdgeS000G004082P01LogH3 : Rat := ((273938676433779416223354448993473744341947621399111 : Rat) / 1917209198622828710790751589638551354815673407302397)
def q11EdgeS000G004082P01LogH4 : Rat := ((54899476111046611059924980 : Rat) / 493997309994547061300850219)
def q11EdgeS000G004082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P01LogP1 : Rat := ((1209567961388126400921 : Rat) / 4989871818126737992937881)
def q11EdgeS000G004082P01LogP2 : Rat := ((1463054653216628039895207087253888829648241 : Rat) / 24898820761335437802477293371929238374229524770161)
def q11EdgeS000G004082P01LogP3 : Rat := ((1769664034290649006415163887078532929772122698419017657768429961 : Rat) / 124241924021576631705084992321496805382950470336756861754843227577675368841)
def q11EdgeS000G004082P01LogP4 : Rat := ((2140528918298827732524832430479597522545986090281744743545739658388087538219794394081 : Rat) / 619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921)
def q11EdgeS000G004082P01LogP5 : Rat := ((2589115199999044434246960210600127490947267052302853638909069991014133668047050719557325468456270475348601 : Rat) / 3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401)
def q11EdgeS000G004082P01LogP6 : Rat := ((3131710794261855342425978451287156096990051443541555800508025301204859447436723502340450924164548936944450649244127358962461521 : Rat) / 15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281)
theorem q11EdgeS000G004082P01LogH6_exact : hsum (q11EdgeS000G004082P01LogY ^ 2) 6 0 = q11EdgeS000G004082P01LogH6 := by
  have hBridge1 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt2 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge6 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge8 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P01LogH5_exact : hsum (q11EdgeS000G004082P01LogY ^ 2) 5 1 = q11EdgeS000G004082P01LogH5 := by
  have hBridge1 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt2 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge6 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge8 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1209567961388126400921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4989871818126737992937881 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH6)) = q11EdgeS000G004082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 5 0 q11EdgeS000G004082P01LogH6 q11EdgeS000G004082P01LogH5 q11EdgeS000G004082P01LogH6_exact hBridge32
theorem q11EdgeS000G004082P01LogH4_exact : hsum (q11EdgeS000G004082P01LogY ^ 2) 4 2 = q11EdgeS000G004082P01LogH4 := by
  have hBridge1 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt2 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge6 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge8 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogH4 = N3.frac (54899476111046611059924980) (493997309994547061300850219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54888589999394117922316691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1209567961388126400921 : Int) * (1 : Int) * (54888589999394117922316691 : Int) = (1209567961388126400921 : Int) * 4989871818126737992937881 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH5) = N3.frac (1209567961388126400921) (54888589999394117922316691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54888589999394117922316691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493997309994547061300850219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54888589999394117922316691 + (1209567961388126400921 : Int) * 9) * (493997309994547061300850219 : Int) = (54899476111046611059924980 : Int) * 9 * 54888589999394117922316691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH5)) = N3.frac (54899476111046611059924980) (493997309994547061300850219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493997309994547061300850219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493997309994547061300850219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54899476111046611059924980 : Int) * 493997309994547061300850219 = (54899476111046611059924980 : Int) * 493997309994547061300850219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH5)) = q11EdgeS000G004082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 4 1 q11EdgeS000G004082P01LogH5 q11EdgeS000G004082P01LogH4 q11EdgeS000G004082P01LogH5_exact hBridge32
theorem q11EdgeS000G004082P01LogH3_exact : hsum (q11EdgeS000G004082P01LogY ^ 2) 3 3 = q11EdgeS000G004082P01LogH3 := by
  have hBridge1 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt2 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge6 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge8 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogH3 = N3.frac (273938676433779416223354448993473744341947621399111) (1917209198622828710790751589638551354815673407302397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P01LogH4 = N3.frac (54899476111046611059924980) (493997309994547061300850219) := rfl
  have hInt19 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493997309994547061300850219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273887028374689815827250227091221622116524772471771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1209567961388126400921 : Int) * (54899476111046611059924980 : Int) * (273887028374689815827250227091221622116524772471771 : Int) = (7378294155657199443460271750303175060406989620 : Int) * 4989871818126737992937881 * 493997309994547061300850219 := rfl
  have hBridge23 : ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH4) = N3.frac (7378294155657199443460271750303175060406989620) (273887028374689815827250227091221622116524772471771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273887028374689815827250227091221622116524772471771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1917209198622828710790751589638551354815673407302397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273887028374689815827250227091221622116524772471771 + (7378294155657199443460271750303175060406989620 : Int) * 7) * (1917209198622828710790751589638551354815673407302397 : Int) = (273938676433779416223354448993473744341947621399111 : Int) * 7 * 273887028374689815827250227091221622116524772471771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH4)) = N3.frac (273938676433779416223354448993473744341947621399111) (1917209198622828710790751589638551354815673407302397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1917209198622828710790751589638551354815673407302397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1917209198622828710790751589638551354815673407302397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273938676433779416223354448993473744341947621399111 : Int) * 1917209198622828710790751589638551354815673407302397 = (273938676433779416223354448993473744341947621399111 : Int) * 1917209198622828710790751589638551354815673407302397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH4)) = q11EdgeS000G004082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 3 2 q11EdgeS000G004082P01LogH4 q11EdgeS000G004082P01LogH3 q11EdgeS000G004082P01LogH4_exact hBridge32
theorem q11EdgeS000G004082P01LogH2_exact : hsum (q11EdgeS000G004082P01LogY ^ 2) 2 4 = q11EdgeS000G004082P01LogH2 := by
  have hBridge1 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt2 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge6 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge8 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogH2 = N3.frac (1366897840984771068864908028626220357455172498637606531072778220979385472416) (6833305821186714743779674577682324296062275868521627396516377516772145286255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P01LogH3 = N3.frac (273938676433779416223354448993473744341947621399111) (1917209198622828710790751589638551354815673407302397) := rfl
  have hInt19 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1917209198622828710790751589638551354815673407302397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1366661164237342948755934915536464859212455173704325479303275503354429057251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1209567961388126400921 : Int) * (273938676433779416223354448993473744341947621399111 : Int) * (1366661164237342948755934915536464859212455173704325479303275503354429057251 : Int) = (47335349485624021794622617951099648543464986656210353900543524991283033 : Int) * 4989871818126737992937881 * 1917209198622828710790751589638551354815673407302397 := rfl
  have hBridge23 : ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH3) = N3.frac (47335349485624021794622617951099648543464986656210353900543524991283033) (1366661164237342948755934915536464859212455173704325479303275503354429057251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1366661164237342948755934915536464859212455173704325479303275503354429057251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6833305821186714743779674577682324296062275868521627396516377516772145286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1366661164237342948755934915536464859212455173704325479303275503354429057251 + (47335349485624021794622617951099648543464986656210353900543524991283033 : Int) * 5) * (6833305821186714743779674577682324296062275868521627396516377516772145286255 : Int) = (1366897840984771068864908028626220357455172498637606531072778220979385472416 : Int) * 5 * 1366661164237342948755934915536464859212455173704325479303275503354429057251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH3)) = N3.frac (1366897840984771068864908028626220357455172498637606531072778220979385472416) (6833305821186714743779674577682324296062275868521627396516377516772145286255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6833305821186714743779674577682324296062275868521627396516377516772145286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6833305821186714743779674577682324296062275868521627396516377516772145286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1366897840984771068864908028626220357455172498637606531072778220979385472416 : Int) * 6833305821186714743779674577682324296062275868521627396516377516772145286255 = (1366897840984771068864908028626220357455172498637606531072778220979385472416 : Int) * 6833305821186714743779674577682324296062275868521627396516377516772145286255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH3)) = q11EdgeS000G004082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 2 3 q11EdgeS000G004082P01LogH3 q11EdgeS000G004082P01LogH2 q11EdgeS000G004082P01LogH3_exact hBridge32
theorem q11EdgeS000G004082P01LogH1_exact : hsum (q11EdgeS000G004082P01LogY ^ 2) 1 5 = q11EdgeS000G004082P01LogH1 := by
  have hBridge1 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt2 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge6 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge8 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogH1 = N3.frac (34102280209285812023639032422821832248605999845930736922682058214524122728765977153398757699385611063) (102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P01LogH2 = N3.frac (1366897840984771068864908028626220357455172498637606531072778220979385472416) (6833305821186714743779674577682324296062275868521627396516377516772145286255) := rfl
  have hInt19 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6833305821186714743779674577682324296062275868521627396516377516772145286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34097320141780974680899231956971929418657569497044564213015453965041755997147191938510000293178125655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1209567961388126400921 : Int) * (1366897840984771068864908028626220357455172498637606531072778220979385472416 : Int) * (34097320141780974680899231956971929418657569497044564213015453965041755997147191938510000293178125655 : Int) = (1653355834945780913266821949967609982810116295390903222201416494122243872928404962919135402495136 : Int) * 4989871818126737992937881 * 6833305821186714743779674577682324296062275868521627396516377516772145286255 := rfl
  have hBridge23 : ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH2) = N3.frac (1653355834945780913266821949967609982810116295390903222201416494122243872928404962919135402495136) (34097320141780974680899231956971929418657569497044564213015453965041755997147191938510000293178125655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34097320141780974680899231956971929418657569497044564213015453965041755997147191938510000293178125655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34097320141780974680899231956971929418657569497044564213015453965041755997147191938510000293178125655 + (1653355834945780913266821949967609982810116295390903222201416494122243872928404962919135402495136 : Int) * 3) * (102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965 : Int) = (34102280209285812023639032422821832248605999845930736922682058214524122728765977153398757699385611063 : Int) * 3 * 34097320141780974680899231956971929418657569497044564213015453965041755997147191938510000293178125655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH2)) = N3.frac (34102280209285812023639032422821832248605999845930736922682058214524122728765977153398757699385611063) (102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34102280209285812023639032422821832248605999845930736922682058214524122728765977153398757699385611063 : Int) * 102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965 = (34102280209285812023639032422821832248605999845930736922682058214524122728765977153398757699385611063 : Int) * 102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH2)) = q11EdgeS000G004082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 1 4 q11EdgeS000G004082P01LogH2 q11EdgeS000G004082P01LogH1 q11EdgeS000G004082P01LogH2_exact hBridge32
theorem q11EdgeS000G004082P01LogH0_exact : hsum (q11EdgeS000G004082P01LogY ^ 2) 0 6 = q11EdgeS000G004082P01LogH0 := by
  have hBridge1 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt2 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge6 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge8 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P01LogH0 = N3.frac (170155006524301886637519155819063660770152086417195444090321808388713532311902082473265912682439885050530737661410517264433396) (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P01LogH1 = N3.frac (34102280209285812023639032422821832248605999845930736922682058214524122728765977153398757699385611063) (102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965) := rfl
  have hInt19 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1209567961388126400921 : Int) * (34102280209285812023639032422821832248605999845930736922682058214524122728765977153398757699385611063 : Int) * (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 : Int) = (13749675183810829398830632370749819642251689593161004948787909745025039339843690038353317252867759024942342605938836996341 : Int) * 4989871818126737992937881 * 102291960425342924042697695870915788255972708491133692639046361895125267991441575815530000879534376965 := rfl
  have hBridge23 : ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH1) = N3.frac (13749675183810829398830632370749819642251689593161004948787909745025039339843690038353317252867759024942342605938836996341) (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 + (13749675183810829398830632370749819642251689593161004948787909745025039339843690038353317252867759024942342605938836996341 : Int) * 1) * (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 : Int) = (170155006524301886637519155819063660770152086417195444090321808388713532311902082473265912682439885050530737661410517264433396 : Int) * 1 * 170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH1)) = N3.frac (170155006524301886637519155819063660770152086417195444090321808388713532311902082473265912682439885050530737661410517264433396) (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170155006524301886637519155819063660770152086417195444090321808388713532311902082473265912682439885050530737661410517264433396 : Int) * 170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 = (170155006524301886637519155819063660770152086417195444090321808388713532311902082473265912682439885050530737661410517264433396 : Int) * 170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P01LogY ^ 2) * q11EdgeS000G004082P01LogH1)) = q11EdgeS000G004082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 0 5 q11EdgeS000G004082P01LogH1 q11EdgeS000G004082P01LogH0 q11EdgeS000G004082P01LogH1_exact hBridge32
theorem q11EdgeS000G004082P01LogP0_exact : (q11EdgeS000G004082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P01LogP0 := by
  have hBridge1 : q11EdgeS000G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P01LogP1_exact : (q11EdgeS000G004082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P01LogP1 := by
  have hBridge1 : q11EdgeS000G004082P01LogP1 = N3.frac (1209567961388126400921) (4989871818126737992937881) := rfl
  have hBridge2 : q11EdgeS000G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt4 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge8 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge10 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1209567961388126400921 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 1 * 4989871818126737992937881 := rfl
  have hBridge15 : (q11EdgeS000G004082P01LogP0 * (q11EdgeS000G004082P01LogY ^ 2)) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1209567961388126400921 : Int) * 4989871818126737992937881 = (1209567961388126400921 : Int) * 4989871818126737992937881 := rfl
  have hBridge19 : (q11EdgeS000G004082P01LogP0 * (q11EdgeS000G004082P01LogY ^ 2)) = q11EdgeS000G004082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 0 q11EdgeS000G004082P01LogP0 q11EdgeS000G004082P01LogP1 q11EdgeS000G004082P01LogP0_exact hBridge19
theorem q11EdgeS000G004082P01LogP2_exact : (q11EdgeS000G004082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P01LogP2 := by
  have hBridge1 : q11EdgeS000G004082P01LogP2 = N3.frac (1463054653216628039895207087253888829648241) (24898820761335437802477293371929238374229524770161) := rfl
  have hBridge2 : q11EdgeS000G004082P01LogP1 = N3.frac (1209567961388126400921) (4989871818126737992937881) := rfl
  have hBridge3 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt4 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge8 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge10 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge9.trans hBridge8
  have hInt11 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24898820761335437802477293371929238374229524770161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1209567961388126400921 : Int) * (1209567961388126400921 : Int) * (24898820761335437802477293371929238374229524770161 : Int) = (1463054653216628039895207087253888829648241 : Int) * 4989871818126737992937881 * 4989871818126737992937881 := rfl
  have hBridge15 : (q11EdgeS000G004082P01LogP1 * (q11EdgeS000G004082P01LogY ^ 2)) = N3.frac (1463054653216628039895207087253888829648241) (24898820761335437802477293371929238374229524770161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24898820761335437802477293371929238374229524770161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24898820761335437802477293371929238374229524770161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1463054653216628039895207087253888829648241 : Int) * 24898820761335437802477293371929238374229524770161 = (1463054653216628039895207087253888829648241 : Int) * 24898820761335437802477293371929238374229524770161 := rfl
  have hBridge19 : (q11EdgeS000G004082P01LogP1 * (q11EdgeS000G004082P01LogY ^ 2)) = q11EdgeS000G004082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 1 q11EdgeS000G004082P01LogP1 q11EdgeS000G004082P01LogP2 q11EdgeS000G004082P01LogP1_exact hBridge19
theorem q11EdgeS000G004082P01LogP3_exact : (q11EdgeS000G004082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P01LogP3 := by
  have hBridge1 : q11EdgeS000G004082P01LogP3 = N3.frac (1769664034290649006415163887078532929772122698419017657768429961) (124241924021576631705084992321496805382950470336756861754843227577675368841) := rfl
  have hBridge2 : q11EdgeS000G004082P01LogP2 = N3.frac (1463054653216628039895207087253888829648241) (24898820761335437802477293371929238374229524770161) := rfl
  have hBridge3 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt4 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge8 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge10 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge9.trans hBridge8
  have hInt11 : (24898820761335437802477293371929238374229524770161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124241924021576631705084992321496805382950470336756861754843227577675368841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1463054653216628039895207087253888829648241 : Int) * (1209567961388126400921 : Int) * (124241924021576631705084992321496805382950470336756861754843227577675368841 : Int) = (1769664034290649006415163887078532929772122698419017657768429961 : Int) * 24898820761335437802477293371929238374229524770161 * 4989871818126737992937881 := rfl
  have hBridge15 : (q11EdgeS000G004082P01LogP2 * (q11EdgeS000G004082P01LogY ^ 2)) = N3.frac (1769664034290649006415163887078532929772122698419017657768429961) (124241924021576631705084992321496805382950470336756861754843227577675368841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124241924021576631705084992321496805382950470336756861754843227577675368841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124241924021576631705084992321496805382950470336756861754843227577675368841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1769664034290649006415163887078532929772122698419017657768429961 : Int) * 124241924021576631705084992321496805382950470336756861754843227577675368841 = (1769664034290649006415163887078532929772122698419017657768429961 : Int) * 124241924021576631705084992321496805382950470336756861754843227577675368841 := rfl
  have hBridge19 : (q11EdgeS000G004082P01LogP2 * (q11EdgeS000G004082P01LogY ^ 2)) = q11EdgeS000G004082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 2 q11EdgeS000G004082P01LogP2 q11EdgeS000G004082P01LogP3 q11EdgeS000G004082P01LogP2_exact hBridge19
theorem q11EdgeS000G004082P01LogP4_exact : (q11EdgeS000G004082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P01LogP4 := by
  have hBridge1 : q11EdgeS000G004082P01LogP4 = N3.frac (2140528918298827732524832430479597522545986090281744743545739658388087538219794394081) (619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921) := rfl
  have hBridge2 : q11EdgeS000G004082P01LogP3 = N3.frac (1769664034290649006415163887078532929772122698419017657768429961) (124241924021576631705084992321496805382950470336756861754843227577675368841) := rfl
  have hBridge3 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt4 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge8 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge10 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge9.trans hBridge8
  have hInt11 : (124241924021576631705084992321496805382950470336756861754843227577675368841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1769664034290649006415163887078532929772122698419017657768429961 : Int) * (1209567961388126400921 : Int) * (619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921 : Int) = (2140528918298827732524832430479597522545986090281744743545739658388087538219794394081 : Int) * 124241924021576631705084992321496805382950470336756861754843227577675368841 * 4989871818126737992937881 := rfl
  have hBridge15 : (q11EdgeS000G004082P01LogP3 * (q11EdgeS000G004082P01LogY ^ 2)) = N3.frac (2140528918298827732524832430479597522545986090281744743545739658388087538219794394081) (619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2140528918298827732524832430479597522545986090281744743545739658388087538219794394081 : Int) * 619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921 = (2140528918298827732524832430479597522545986090281744743545739658388087538219794394081 : Int) * 619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921 := rfl
  have hBridge19 : (q11EdgeS000G004082P01LogP3 * (q11EdgeS000G004082P01LogY ^ 2)) = q11EdgeS000G004082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 3 q11EdgeS000G004082P01LogP3 q11EdgeS000G004082P01LogP4 q11EdgeS000G004082P01LogP3_exact hBridge19
theorem q11EdgeS000G004082P01LogP5_exact : (q11EdgeS000G004082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P01LogP5 := by
  have hBridge1 : q11EdgeS000G004082P01LogP5 = N3.frac (2589115199999044434246960210600127490947267052302853638909069991014133668047050719557325468456270475348601) (3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401) := rfl
  have hBridge2 : q11EdgeS000G004082P01LogP4 = N3.frac (2140528918298827732524832430479597522545986090281744743545739658388087538219794394081) (619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921) := rfl
  have hBridge3 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt4 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge8 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge10 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge9.trans hBridge8
  have hInt11 : (619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2140528918298827732524832430479597522545986090281744743545739658388087538219794394081 : Int) * (1209567961388126400921 : Int) * (3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401 : Int) = (2589115199999044434246960210600127490947267052302853638909069991014133668047050719557325468456270475348601 : Int) * 619951275305108630561804217399489625793773990855355712963917344818941018129948944336545459875965921 * 4989871818126737992937881 := rfl
  have hBridge15 : (q11EdgeS000G004082P01LogP4 * (q11EdgeS000G004082P01LogY ^ 2)) = N3.frac (2589115199999044434246960210600127490947267052302853638909069991014133668047050719557325468456270475348601) (3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2589115199999044434246960210600127490947267052302853638909069991014133668047050719557325468456270475348601 : Int) * 3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401 = (2589115199999044434246960210600127490947267052302853638909069991014133668047050719557325468456270475348601 : Int) * 3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401 := rfl
  have hBridge19 : (q11EdgeS000G004082P01LogP4 * (q11EdgeS000G004082P01LogY ^ 2)) = q11EdgeS000G004082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 4 q11EdgeS000G004082P01LogP4 q11EdgeS000G004082P01LogP5 q11EdgeS000G004082P01LogP4_exact hBridge19
theorem q11EdgeS000G004082P01LogP6_exact : (q11EdgeS000G004082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P01LogP6 := by
  have hBridge1 : q11EdgeS000G004082P01LogP6 = N3.frac (3131710794261855342425978451287156096990051443541555800508025301204859447436723502340450924164548936944450649244127358962461521) (15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281) := rfl
  have hBridge2 : q11EdgeS000G004082P01LogP5 = N3.frac (2589115199999044434246960210600127490947267052302853638909069991014133668047050719557325468456270475348601) (3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401) := rfl
  have hBridge3 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hInt4 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge8 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge10 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge9.trans hBridge8
  have hInt11 : (3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2589115199999044434246960210600127490947267052302853638909069991014133668047050719557325468456270475348601 : Int) * (1209567961388126400921 : Int) * (15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281 : Int) = (3131710794261855342425978451287156096990051443541555800508025301204859447436723502340450924164548936944450649244127358962461521 : Int) * 3093477397256692287420369548848962017281996995047314237915873099617609223137495250604137443003400314391014460341901425953401 * 4989871818126737992937881 := rfl
  have hBridge15 : (q11EdgeS000G004082P01LogP5 * (q11EdgeS000G004082P01LogY ^ 2)) = N3.frac (3131710794261855342425978451287156096990051443541555800508025301204859447436723502340450924164548936944450649244127358962461521) (15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3131710794261855342425978451287156096990051443541555800508025301204859447436723502340450924164548936944450649244127358962461521 : Int) * 15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281 = (3131710794261855342425978451287156096990051443541555800508025301204859447436723502340450924164548936944450649244127358962461521 : Int) * 15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281 := rfl
  have hBridge19 : (q11EdgeS000G004082P01LogP5 * (q11EdgeS000G004082P01LogY ^ 2)) = q11EdgeS000G004082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01LogY ^ 2) 5 q11EdgeS000G004082P01LogP5 q11EdgeS000G004082P01LogP6 q11EdgeS000G004082P01LogP5_exact hBridge19
def q11EdgeS000G004082P01LogPositive : QI := ⟨((779243448027 : Rat) / 549755813888), ((194810862007 : Rat) / 137438953472)⟩
theorem q11EdgeS000G004082P01LogPositive_exact : logPos q11EdgeS000G004082P01LogArgument q11EdgeS000G004082P01LogK = q11EdgeS000G004082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P01LogArgument q11EdgeS000G004082P01LogK q11EdgeS000G004082P01LogDown q11EdgeS000G004082P01LogUp q11EdgeS000G004082P01LogY q11EdgeS000G004082P01LogH0 q11EdgeS000G004082P01LogP6 q11EdgeS000G004082P01LogPositive
    q11EdgeS000G004082P01LogDown_exact q11EdgeS000G004082P01LogUp_exact q11EdgeS000G004082P01LogY_exact q11EdgeS000G004082P01LogH0_exact q11EdgeS000G004082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P01LogDown = N3.frac (1134290471365) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P01LogUp = N3.frac (567145235683) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082P01LogY = N3.frac (34778843589) (2233802099141) := rfl
  have hBridge7 : q11EdgeS000G004082P01LogH0 = N3.frac (170155006524301886637519155819063660770152086417195444090321808388713532311902082473265912682439885050530737661410517264433396) (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055) := rfl
  have hBridge8 : q11EdgeS000G004082P01LogP6 = N3.frac (3131710794261855342425978451287156096990051443541555800508025301204859447436723502340450924164548936944450649244127358962461521) (15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134290471365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134290471364 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233802099141 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233802099140 rfl
  have hInt15 : (0 : Int) * 2233802099141 ≤ (34778843589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34778843589 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G004082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34778843589 : Int) * (170155006524301886637519155819063660770152086417195444090321808388713532311902082473265912682439885050530737661410517264433396 : Int) * (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 : Int) = (5917794357793969842783887859222534242358874693245651750060696562626696053203340089421093451187908189067547886562988021059313232192098244 : Int) * 2233802099141 * 170141256849118075808120325186692910950509834727602283085373020478968507272562238783227559365187017291505795318804578427437055 := rfl
  have hBridge21 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0) = N3.frac (5917794357793969842783887859222534242358874693245651750060696562626696053203340089421093451187908189067547886562988021059313232192098244) (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5917794357793969842783887859222534242358874693245651750060696562626696053203340089421093451187908189067547886562988021059313232192098244 : Int) * (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 : Int) = (11835588715587939685567775718445068484717749386491303500121393125253392106406680178842186902375816378135095773125976042118626464384196488 : Int) * 1 * 380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) = N3.frac (11835588715587939685567775718445068484717749386491303500121393125253392106406680178842186902375816378135095773125976042118626464384196488) (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34481093590679363685240251055095832580038103990302130270398487714124981411514856175451108943106503805974919529389602138005110250469440425005207792175979516161621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34778843589 : Int) * (3131710794261855342425978451287156096990051443541555800508025301204859447436723502340450924164548936944450649244127358962461521 : Int) * (34481093590679363685240251055095832580038103990302130270398487714124981411514856175451108943106503805974919529389602138005110250469440425005207792175979516161621 : Int) = (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869 : Int) * 2233802099141 * 15436055684583220473423871094832858224325032734545881834999349409864652985413789829422021944817770856502187322290090535706944684420211579585393683281 := rfl
  have hBridge31 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) = N3.frac (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869) (34481093590679363685240251055095832580038103990302130270398487714124981411514856175451108943106503805974919529389602138005110250469440425005207792175979516161621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233802099141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34778843589 : Int) * (34778843589 : Int) * (4989871818126737992937881 : Int) = (1209567961388126400921 : Int) * 2233802099141 * 2233802099141 := rfl
  have hBridge36 : (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) = N3.frac (1209567961388126400921) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G004082P01LogY ^ 2) = (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogY) := pow_two q11EdgeS000G004082P01LogY
  have hBridge38 : (q11EdgeS000G004082P01LogY ^ 2) = N3.frac (1209567961388126400921) (4989871818126737992937881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4989871818126737992937881 - (1209567961388126400921 : Int) * 1) * (4989871818126737992937881 : Int) = (4988662250165349866536960 : Int) * 1 * 4989871818126737992937881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2)) = N3.frac (4988662250165349866536960) (4989871818126737992937881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34481093590679363685240251055095832580038103990302130270398487714124981411514856175451108943106503805974919529389602138005110250469440425005207792175979516161621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4989871818126737992937881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34472735214432222198957101472903933504520552485870194071274632874679101985875325601016347444543955719567554175580898318137709447524229470643497257244728607375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4988662250165349866536960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869 : Int) * 4989871818126737992937881 * (34472735214432222198957101472903933504520552485870194071274632874679101985875325601016347444543955719567554175580898318137709447524229470643497257244728607375360 : Int) = (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869 : Int) * 34481093590679363685240251055095832580038103990302130270398487714124981411514856175451108943106503805974919529389602138005110250469440425005207792175979516161621 * (4988662250165349866536960 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))) = N3.frac (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869) (34472735214432222198957101472903933504520552485870194071274632874679101985875325601016347444543955719567554175580898318137709447524229470643497257244728607375360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34472735214432222198957101472903933504520552485870194071274632874679101985875325601016347444543955719567554175580898318137709447524229470643497257244728607375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869 : Int) * (17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680 : Int) = (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869 : Int) * 1 * 34472735214432222198957101472903933504520552485870194071274632874679101985875325601016347444543955719567554175580898318137709447524229470643497257244728607375360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2)))) = N3.frac (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869) (17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G004082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G004082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G004082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G004082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((567145235683 : Int) * 1099511627776 - (1134290471365 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G004082P01LogUp - q11EdgeS000G004082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134290471365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134290471365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134290471365 : Int) = (1 : Int) * 1099511627776 * (1134290471365 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G004082P01LogUp - q11EdgeS000G004082P01LogDown) / q11EdgeS000G004082P01LogDown) = N3.frac (1) (1134290471365) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11835588715587939685567775718445068484717749386491303500121393125253392106406680178842186902375816378135095773125976042118626464384196488 : Int) * 17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680 - (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869 : Int) * 380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755) * (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) = (5904375463393655427916566729723359802807860743599455655644202333742905305242330713653324581566260872171729541239996552583112943074738484311981970640246684992089 : Int) * 380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 * 17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) = N3.frac (5904375463393655427916566729723359802807860743599455655644202333742905305242330713653324581566260872171729541239996552583112943074738484311981970640246684992089) (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G004082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5904375463393655427916566729723359802807860743599455655644202333742905305242330713653324581566260872171729541239996552583112943074738484311981970640246684992089 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480) * (18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 : Int) = (25629601181430745790168133388584316294339602984638997308451495998350905755868053399234172489855244145439131581583669418485745587301452000995762893942848397980787400700727662857 : Int) * 189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) + ((q11EdgeS000G004082P01LogK : Rat) * L2.lo)) = N3.frac (25629601181430745790168133388584316294339602984638997308451495998350905755868053399234172489855244145439131581583669418485745587301452000995762893942848397980787400700727662857) (18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11835588715587939685567775718445068484717749386491303500121393125253392106406680178842186902375816378135095773125976042118626464384196488 : Int) * 17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680 + (108917279879616025663177140367600457621844712843995433407584298689858419969130773662538818119249347976727272711591006494151106561290038869 : Int) * 380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755) * (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) = (5904375463393655427918962909880711355372450640687542865711882917425473204777297568224501466805581749192305395238620038238600943074393486454853294984595065847207 : Int) * 380061896700048001254745952335542157200992654378682959889890371258927432787880853627544203773036952623806309891912358601970458207647069755 * 17236367607216111099478550736451966752260276242935097035637316437339550992937662800508173722271977859783777087790449159068854723762114735321748628622364303687680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) = N3.frac (5904375463393655427918962909880711355372450640687542865711882917425473204777297568224501466805581749192305395238620038238600943074393486454853294984595065847207) (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134290471365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5904375463393655427918962909880711355372450640687542865711882917425473204777297568224501466805581749192305395238620038238600943074393486454853294984595065847207 : Int) * 1134290471365 + (1 : Int) * 189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480) * (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) = (5904375463560808417797484406151487760371570347168956431079452787482900036708934475423086951244607957960259675493979986221879522283987076128835138615489732853159 : Int) * 189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 * 1134290471365 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) + ((q11EdgeS000G004082P01LogUp - q11EdgeS000G004082P01LogDown) / q11EdgeS000G004082P01LogDown)) = N3.frac (5904375463560808417797484406151487760371570347168956431079452787482900036708934475423086951244607957960259675493979986221879522283987076128835138615489732853159) (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G004082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5904375463560808417797484406151487760371570347168956431079452787482900036708934475423086951244607957960259675493979986221879522283987076128835138615489732853159 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480) * (18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 : Int) = (25629601181446686741540291225859524042919795333097425123315175553393608131876146729940886403918027927196458657174181402982244617904921704032678479641739996876637436351905261303 : Int) * 189600043679377222094264058100971634274863038672286067392010480810735060922314290805589910944991756457621547965694940749757401961383262088539234914846007340564480 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) + ((q11EdgeS000G004082P01LogUp - q11EdgeS000G004082P01LogDown) / q11EdgeS000G004082P01LogDown)) + ((q11EdgeS000G004082P01LogK : Rat) * L2.hi)) = N3.frac (25629601181446686741540291225859524042919795333097425123315175553393608131876146729940886403918027927196458657174181402982244617904921704032678479641739996876637436351905261303) (18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558486896054 : Int) * 18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 ≤ (25629601181430745790168133388584316294339602984638997308451495998350905755868053399234172489855244145439131581583669418485745587301452000995762893942848397980787400700727662857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10505140239458145812787102752351190973499120681889474905754012294942994138606938765776317550956957670712863860562314065900211970716519910792606055357616726649035615572204716032 rfl
  have hInt114 : (25629601181430745790168133388584316294339602984638997308451495998350905755868053399234172489855244145439131581583669418485745587301452000995762893942848397980787400700727662857 : Int) * 1099511627776 < ((1558486896054 : Int)+1) * 18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7576528965194375520360333208511124612101068400474232387948159108058320112559814126297305242716725157963507519833092728624686745388298632502227596647198121350964384427795283967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) + ((q11EdgeS000G004082P01LogK : Rat) * L2.lo))) = N3.frac (1558486896054) 1099511627776 := root129_rdn_cert (1558486896054 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558486896056 : Int)-1) * 18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 < (25629601181446686741540291225859524042919795333097425123315175553393608131876146729940886403918027927196458657174181402982244617904921704032678479641739996876637436351905261303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9950732426304948907699066921464317312605102586084842717904919526503186882908685976822268099215101539398120975148632183402326034230087617590500904300158868662949014200152752127 rfl
  have hInt118 : (25629601181446686741540291225859524042919795333097425123315175553393608131876146729940886403918027927196458657174181402982244617904921704032678479641739996876637436351905261303 : Int) * 1099511627776 ≤ (1558486896056 : Int) * 18081669204652521333147435960862315585600189082363707293702171403001314251166752892073622793673682828676371380395406794524898716104818543294833652004814848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8130936778347572425448369039397998272995086496278864575797251876498127368258066915251354694458581289278250405246774611122572681874730925704332747704655979337050985799847247872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) + ((q11EdgeS000G004082P01LogUp - q11EdgeS000G004082P01LogDown) / q11EdgeS000G004082P01LogDown)) + ((q11EdgeS000G004082P01LogK : Rat) * L2.hi))) = N3.frac (1558486896056) 1099511627776 := root129_rup_cert (1558486896056 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G004082P01LogPositive.lo = N3.frac (779243448027) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G004082P01LogPositive.hi = N3.frac (194810862007) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558486896054 : Int) * 549755813888 = (779243448027 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) + ((q11EdgeS000G004082P01LogK : Rat) * L2.lo))) = q11EdgeS000G004082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558486896056 : Int) * 137438953472 = (194810862007 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P01LogY * q11EdgeS000G004082P01LogP6) / ((1 : Rat) - (q11EdgeS000G004082P01LogY ^ 2))))) + ((q11EdgeS000G004082P01LogUp - q11EdgeS000G004082P01LogDown) / q11EdgeS000G004082P01LogDown)) + ((q11EdgeS000G004082P01LogK : Rat) * L2.hi))) = q11EdgeS000G004082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G004082P01LogValue : QI := ⟨((779243448027 : Rat) / 549755813888), ((194810862007 : Rat) / 137438953472)⟩
theorem q11EdgeS000G004082P01LogValue_exact : logI q11EdgeS000G004082P01LogArgument = q11EdgeS000G004082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P01LogArgument q11EdgeS000G004082P01LogK q11EdgeS000G004082P01LogPositive q11EdgeS000G004082P01LogValue q11EdgeS000G004082P01LogK_exact q11EdgeS000G004082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P01LogArgument = N3.frac (2579139382591965335552472584325651488689) (625014890895145571705946366805506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (625014890895145571705946366805506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625014890895145571705946366805506249999 rfl
  have hInt7 : (0 : Int) * 625014890895145571705946366805506250000 < (2579139382591965335552472584325651488689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579139382591965335552472584325651488688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P01LogPositive.lo = N3.frac (779243448027) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G004082P01LogPositive.hi = N3.frac (194810862007) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G004082P01LogValue.lo = N3.frac (779243448027) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G004082P01LogValue.hi = N3.frac (194810862007) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (779243448027 : Int) * 549755813888 = (779243448027 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G004082P01LogPositive.lo = q11EdgeS000G004082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194810862007 : Int) * 137438953472 = (194810862007 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G004082P01LogPositive.hi = q11EdgeS000G004082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P01AtanMagnitude : Rat := ((50784843586969037383 : Rat) / 197596657500000000)
def q11EdgeS000G004082P01AtanReduced : Rat := ((197596657500000000 : Rat) / 50784843586969037383)
def q11EdgeS000G004082P01AtanRatio : Rat := ((197596657500000000 : Rat) / 50784843586969037383)
def q11EdgeS000G004082P01AtanDown : Rat := ((2139022267 : Rat) / 549755813888)
def q11EdgeS000G004082P01AtanUp : Rat := ((4278044535 : Rat) / 1099511627776)
def q11EdgeS000G004082P01AtanIndex : Nat := 0
theorem q11EdgeS000G004082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P01AtanArgument = q11EdgeS000G004082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P01AtanArgument = N3.frac (50784843586969037383) (197596657500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197596657500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197596657499999999 rfl
  have hInt5 : (0 : Int) * 197596657500000000 ≤ (50784843586969037383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50784843586969037383 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P01AtanMagnitude = N3.frac (50784843586969037383) (197596657500000000) := rfl
  have hInt8 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50784843586969037383 : Int) * 197596657500000000 = (50784843586969037383 : Int) * 197596657500000000 := rfl
  have hBridge11 : q11EdgeS000G004082P01AtanArgument = q11EdgeS000G004082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P01AtanMagnitude = q11EdgeS000G004082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P01AtanMagnitude = N3.frac (50784843586969037383) (197596657500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197596657500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197596657499999999 rfl
  have hInt5 : (1 : Int) * 197596657500000000 < (50784843586969037383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50587246929469037382 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197596657500000000 * (50784843586969037383 : Int) = (197596657500000000 : Int) * 1 * (50784843586969037383 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P01AtanMagnitude) = N3.frac (197596657500000000) (50784843586969037383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P01AtanReduced = N3.frac (197596657500000000) (50784843586969037383) := rfl
  have hInt14 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197596657500000000 : Int) * 50784843586969037383 = (197596657500000000 : Int) * 50784843586969037383 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P01AtanMagnitude) = q11EdgeS000G004082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P01AtanIndex_exact : atIdx q11EdgeS000G004082P01AtanReduced = q11EdgeS000G004082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P01AtanReduced = N3.frac (197596657500000000) (50784843586969037383) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (50784843586969037383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50784843586969037382 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197596657500000000 : Int) * 8 < (1 : Int) * 50784843586969037383 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49204070326969037382 rfl
  have hBridge13 : q11EdgeS000G004082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P01AtanIndex]
theorem q11EdgeS000G004082P01AtanRatio_exact : (q11EdgeS000G004082P01AtanReduced - (q11EdgeS000G004082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P01AtanReduced * ((q11EdgeS000G004082P01AtanIndex : Rat) / 4)) = q11EdgeS000G004082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P01AtanReduced = N3.frac (197596657500000000) (50784843586969037383) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197596657500000000 : Int) * 1 - (0 : Int) * 50784843586969037383) * (50784843586969037383 : Int) = (197596657500000000 : Int) * 50784843586969037383 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P01AtanReduced - ((q11EdgeS000G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (197596657500000000) (50784843586969037383) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197596657500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 50784843586969037383 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P01AtanReduced * ((q11EdgeS000G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P01AtanReduced * ((q11EdgeS000G004082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197596657500000000 : Int) * 1 * (50784843586969037383 : Int) = (197596657500000000 : Int) * 50784843586969037383 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P01AtanReduced - ((q11EdgeS000G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P01AtanReduced * ((q11EdgeS000G004082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197596657500000000) (50784843586969037383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P01AtanRatio = N3.frac (197596657500000000) (50784843586969037383) := rfl
  have hInt35 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50784843586969037383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197596657500000000 : Int) * 50784843586969037383 = (197596657500000000 : Int) * 50784843586969037383 := rfl
  have hBridge38 : ((q11EdgeS000G004082P01AtanReduced - ((q11EdgeS000G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P01AtanReduced * ((q11EdgeS000G004082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P01AtanDown_exact : rdn q11EdgeS000G004082P01AtanRatio = q11EdgeS000G004082P01AtanDown := by
  have hBridge1 : q11EdgeS000G004082P01AtanRatio = N3.frac (197596657500000000) (50784843586969037383) := rfl
  have hInt2 : 0 < (50784843586969037383 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4278044534 : Int) * 50784843586969037383 ≤ (197596657500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13643914716415185478 rfl
  have hInt4 : (197596657500000000 : Int) * 1099511627776 < ((4278044534 : Int)+1) * 50784843586969037383 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37140928870553851904 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P01AtanRatio) = N3.frac (4278044534) 1099511627776 := root129_rdn_cert (4278044534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4278044534 : Int) * 549755813888 = (2139022267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P01AtanRatio) = q11EdgeS000G004082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P01AtanUp_exact : rup q11EdgeS000G004082P01AtanRatio = q11EdgeS000G004082P01AtanUp := by
  have hBridge1 : q11EdgeS000G004082P01AtanRatio = N3.frac (197596657500000000) (50784843586969037383) := rfl
  have hInt2 : 0 < (50784843586969037383 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4278044535 : Int)-1) * 50784843586969037383 < (197596657500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13643914716415185477 rfl
  have hInt4 : (197596657500000000 : Int) * 1099511627776 ≤ (4278044535 : Int) * 50784843586969037383 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37140928870553851905 rfl
  have hBridge5 : (rup q11EdgeS000G004082P01AtanRatio) = N3.frac (4278044535) 1099511627776 := root129_rup_cert (4278044535 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P01AtanUp = N3.frac (4278044535) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4278044535 : Int) * 1099511627776 = (4278044535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P01AtanRatio) = q11EdgeS000G004082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P01AtanH0 : Rat := ((8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G004082P01AtanH1 : Rat := ((9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G004082P01AtanH2 : Rat := ((19131433997346510487414303876561385891704211382741094201130702617036893037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G004082P01AtanH3 : Rat := ((9042934904030956067161359936607509640672021531855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G004082P01AtanH4 : Rat := ((3324504825193901734068383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G004082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P01AtanP1 : Rat := ((4575416258721819289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G004082P01AtanP2 : Rat := ((20934433940575969984978224209972465521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G004082P01AtanP3 : Rat := ((95783749418849177175993397731319546956852752189945234569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G004082P01AtanP4 : Rat := ((438250524412339134804230595547950353158693795298118097640065684967533801441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G004082P01AtanP5 : Rat := ((2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G004082P01AtanP6 : Rat := ((9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G004082P01AtanH6_exact : hsum (-q11EdgeS000G004082P01AtanDown ^ 2) 6 0 = q11EdgeS000G004082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge8 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (-4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P01AtanH5_exact : hsum (-q11EdgeS000G004082P01AtanDown ^ 2) 5 1 = q11EdgeS000G004082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge8 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (-4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4575416258721819289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH6)) = q11EdgeS000G004082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P01AtanDown ^ 2) 5 0 q11EdgeS000G004082P01AtanH6 q11EdgeS000G004082P01AtanH5 q11EdgeS000G004082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ced6beed34e7accf : q11EdgeS000G004082P01AtanH4 = N3.frac (3324504825193901734068383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanH4_exact : hsum (-q11EdgeS000G004082P01AtanDown ^ 2) 4 2 = q11EdgeS000G004082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge8 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (-4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P01AtanH4 = N3.frac (3324504825193901734068383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ced6beed34e7accf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4575416258721819289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4575416258721819289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH5) = N3.frac (-4575416258721819289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4575416258721819289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324504825193901734068383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH5)) = N3.frac (3324504825193901734068383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324504825193901734068383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324504825193901734068383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH5)) = q11EdgeS000G004082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P01AtanDown ^ 2) 4 1 q11EdgeS000G004082P01AtanH5 q11EdgeS000G004082P01AtanH4 q11EdgeS000G004082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ac3721d915b22fa5 : q11EdgeS000G004082P01AtanH3 = N3.frac (9042934904030956067161359936607509640672021531855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanH3_exact : hsum (-q11EdgeS000G004082P01AtanDown ^ 2) 3 3 = q11EdgeS000G004082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge8 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (-4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P01AtanH3 = N3.frac (9042934904030956067161359936607509640672021531855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac3721d915b22fa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P01AtanH4 = N3.frac (3324504825193901734068383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ced6beed34e7accf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4575416258721819289 : Int) * (3324504825193901734068383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-15210993429391317705709403498791921294439687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH4) = N3.frac (-15210993429391317705709403498791921294439687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-15210993429391317705709403498791921294439687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042934904030956067161359936607509640672021531855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH4)) = N3.frac (9042934904030956067161359936607509640672021531855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042934904030956067161359936607509640672021531855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042934904030956067161359936607509640672021531855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH4)) = q11EdgeS000G004082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P01AtanDown ^ 2) 3 2 q11EdgeS000G004082P01AtanH4 q11EdgeS000G004082P01AtanH3 q11EdgeS000G004082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_60db80267e67079a : q11EdgeS000G004082P01AtanH2 = N3.frac (19131433997346510487414303876561385891704211382741094201130702617036893037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanH2_exact : hsum (-q11EdgeS000G004082P01AtanDown ^ 2) 2 4 = q11EdgeS000G004082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge8 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (-4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P01AtanH2 = N3.frac (19131433997346510487414303876561385891704211382741094201130702617036893037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_60db80267e67079a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P01AtanH3 = N3.frac (9042934904030956067161359936607509640672021531855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac3721d915b22fa5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4575416258721819289 : Int) * (9042934904030956067161359936607509640672021531855 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-41375191386466270967874734105732498052537623043465955962906266951095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH3) = N3.frac (-41375191386466270967874734105732498052537623043465955962906266951095) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-41375191386466270967874734105732498052537623043465955962906266951095 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131433997346510487414303876561385891704211382741094201130702617036893037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH3)) = N3.frac (19131433997346510487414303876561385891704211382741094201130702617036893037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131433997346510487414303876561385891704211382741094201130702617036893037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131433997346510487414303876561385891704211382741094201130702617036893037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH3)) = q11EdgeS000G004082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P01AtanDown ^ 2) 2 3 q11EdgeS000G004082P01AtanH3 q11EdgeS000G004082P01AtanH2 q11EdgeS000G004082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_057b5681169ee806 : q11EdgeS000G004082P01AtanH1 = N3.frac (9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanH1_exact : hsum (-q11EdgeS000G004082P01AtanDown ^ 2) 1 5 = q11EdgeS000G004082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge8 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (-4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P01AtanH1 = N3.frac (9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_057b5681169ee806
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P01AtanH2 = N3.frac (19131433997346510487414303876561385891704211382741094201130702617036893037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_60db80267e67079a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4575416258721819289 : Int) * (19131433997346510487414303876561385891704211382741094201130702617036893037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-87534274164122591029197996425227826416524759416866827871158822224295934946396804964736390693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH2) = N3.frac (-87534274164122591029197996425227826416524759416866827871158822224295934946396804964736390693) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-87534274164122591029197996425227826416524759416866827871158822224295934946396804964736390693 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH2)) = N3.frac (9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH2)) = q11EdgeS000G004082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P01AtanDown ^ 2) 1 4 q11EdgeS000G004082P01AtanH2 q11EdgeS000G004082P01AtanH1 q11EdgeS000G004082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed8b86011266c634 : q11EdgeS000G004082P01AtanH0 = N3.frac (8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanH0_exact : hsum (-q11EdgeS000G004082P01AtanDown ^ 2) 0 6 = q11EdgeS000G004082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge8 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (-4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P01AtanH0 = N3.frac (8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed8b86011266c634
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P01AtanH1 = N3.frac (9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_057b5681169ee806
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4575416258721819289 : Int) * (9636885225447129413214635140385733726728754269466887622581632970219431107489427959743946241780187 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-44092761343946880878259093324996573625961316944976380323661274656905589571740822186124722616638162360376242674627043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH1) = N3.frac (-44092761343946880878259093324996573625961316944976380323661274656905589571740822186124722616638162360376242674627043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-44092761343946880878259093324996573625961316944976380323661274656905589571740822186124722616638162360376242674627043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH1)) = N3.frac (8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P01AtanDown ^ 2)) * q11EdgeS000G004082P01AtanH1)) = q11EdgeS000G004082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P01AtanDown ^ 2) 0 5 q11EdgeS000G004082P01AtanH1 q11EdgeS000G004082P01AtanH0 q11EdgeS000G004082P01AtanH1_exact hBridge33
theorem q11EdgeS000G004082P01AtanP0_exact : (q11EdgeS000G004082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0078fea1c56ccb0d : q11EdgeS000G004082P01AtanP1 = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanP1_exact : (q11EdgeS000G004082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P01AtanP1 = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0078fea1c56ccb0d
  have hBridge2 : q11EdgeS000G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge10 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4575416258721819289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P01AtanP0 * (q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4575416258721819289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4575416258721819289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P01AtanP0 * (q11EdgeS000G004082P01AtanDown ^ 2)) = q11EdgeS000G004082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01AtanDown ^ 2) 0 q11EdgeS000G004082P01AtanP0 q11EdgeS000G004082P01AtanP1 q11EdgeS000G004082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_760e31071bc9fcda : q11EdgeS000G004082P01AtanP2 = N3.frac (20934433940575969984978224209972465521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanP2_exact : (q11EdgeS000G004082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P01AtanP2 = N3.frac (20934433940575969984978224209972465521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_760e31071bc9fcda
  have hBridge2 : q11EdgeS000G004082P01AtanP1 = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0078fea1c56ccb0d
  have hBridge3 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge10 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4575416258721819289 : Int) * (4575416258721819289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20934433940575969984978224209972465521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P01AtanP1 * (q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (20934433940575969984978224209972465521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20934433940575969984978224209972465521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20934433940575969984978224209972465521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P01AtanP1 * (q11EdgeS000G004082P01AtanDown ^ 2)) = q11EdgeS000G004082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01AtanDown ^ 2) 1 q11EdgeS000G004082P01AtanP1 q11EdgeS000G004082P01AtanP2 q11EdgeS000G004082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2008b1c0d6cb0e8f : q11EdgeS000G004082P01AtanP3 = N3.frac (95783749418849177175993397731319546956852752189945234569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanP3_exact : (q11EdgeS000G004082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P01AtanP3 = N3.frac (95783749418849177175993397731319546956852752189945234569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2008b1c0d6cb0e8f
  have hBridge2 : q11EdgeS000G004082P01AtanP2 = N3.frac (20934433940575969984978224209972465521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_760e31071bc9fcda
  have hBridge3 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge10 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20934433940575969984978224209972465521 : Int) * (4575416258721819289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (95783749418849177175993397731319546956852752189945234569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P01AtanP2 * (q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (95783749418849177175993397731319546956852752189945234569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95783749418849177175993397731319546956852752189945234569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (95783749418849177175993397731319546956852752189945234569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P01AtanP2 * (q11EdgeS000G004082P01AtanDown ^ 2)) = q11EdgeS000G004082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01AtanDown ^ 2) 2 q11EdgeS000G004082P01AtanP2 q11EdgeS000G004082P01AtanP3 q11EdgeS000G004082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ec4200c951cb5f4 : q11EdgeS000G004082P01AtanP4 = N3.frac (438250524412339134804230595547950353158693795298118097640065684967533801441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanP4_exact : (q11EdgeS000G004082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P01AtanP4 = N3.frac (438250524412339134804230595547950353158693795298118097640065684967533801441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ec4200c951cb5f4
  have hBridge2 : q11EdgeS000G004082P01AtanP3 = N3.frac (95783749418849177175993397731319546956852752189945234569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2008b1c0d6cb0e8f
  have hBridge3 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge10 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95783749418849177175993397731319546956852752189945234569 : Int) * (4575416258721819289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (438250524412339134804230595547950353158693795298118097640065684967533801441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P01AtanP3 * (q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (438250524412339134804230595547950353158693795298118097640065684967533801441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (438250524412339134804230595547950353158693795298118097640065684967533801441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (438250524412339134804230595547950353158693795298118097640065684967533801441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P01AtanP3 * (q11EdgeS000G004082P01AtanDown ^ 2)) = q11EdgeS000G004082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01AtanDown ^ 2) 3 q11EdgeS000G004082P01AtanP3 q11EdgeS000G004082P01AtanP4 q11EdgeS000G004082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ae23b76a206bec1 : q11EdgeS000G004082P01AtanP5 = N3.frac (2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanP5_exact : (q11EdgeS000G004082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P01AtanP5 = N3.frac (2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7ae23b76a206bec1
  have hBridge2 : q11EdgeS000G004082P01AtanP4 = N3.frac (438250524412339134804230595547950353158693795298118097640065684967533801441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ec4200c951cb5f4
  have hBridge3 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge10 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (438250524412339134804230595547950353158693795298118097640065684967533801441 : Int) * (4575416258721819289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P01AtanP4 * (q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P01AtanP4 * (q11EdgeS000G004082P01AtanDown ^ 2)) = q11EdgeS000G004082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01AtanDown ^ 2) 4 q11EdgeS000G004082P01AtanP4 q11EdgeS000G004082P01AtanP5 q11EdgeS000G004082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1a3bf2be92bc6d4 : q11EdgeS000G004082P01AtanP6 = N3.frac (9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanP6_exact : (q11EdgeS000G004082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P01AtanP6 = N3.frac (9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b1a3bf2be92bc6d4
  have hBridge2 : q11EdgeS000G004082P01AtanP5 = N3.frac (2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7ae23b76a206bec1
  have hBridge3 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2139022267 : Int) * (2139022267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4575416258721819289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P01AtanDown ^ 2) = (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanDown) := pow_two q11EdgeS000G004082P01AtanDown
  have hBridge10 : (q11EdgeS000G004082P01AtanDown ^ 2) = N3.frac (4575416258721819289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2005178574789580055128122091162379347089597334375040760237187115464945147914258464417609795449 : Int) * (4575416258721819289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P01AtanP5 * (q11EdgeS000G004082P01AtanDown ^ 2)) = N3.frac (9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P01AtanP5 * (q11EdgeS000G004082P01AtanDown ^ 2)) = q11EdgeS000G004082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P01AtanDown ^ 2) 5 q11EdgeS000G004082P01AtanP5 q11EdgeS000G004082P01AtanP6 q11EdgeS000G004082P01AtanP5_exact hBridge19
def q11EdgeS000G004082P01AtanSeries : QI := ⟨((73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Rat) / (45045 * 2 ^ 507)), ((73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G004082P01AtanShifted : QI := ⟨((73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Rat) / (45045 * 2 ^ 507)), ((73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G004082P01AtanPositive : QI := ⟨((564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721 : Rat) / (859165191650390625 * 2 ^ 507)), ((564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G004082P01AtanValue : QI := ⟨((1722830803231 : Rat) / 1099511627776), ((1722830803233 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_56bf85987211fcaf : q11EdgeS000G004082P01AtanSeries.lo = N3.frac (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aeb7751d51eb87c6 : q11EdgeS000G004082P01AtanSeries.hi = N3.frac (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanSeries_exact : atser q11EdgeS000G004082P01AtanRatio = q11EdgeS000G004082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P01AtanRatio q11EdgeS000G004082P01AtanDown q11EdgeS000G004082P01AtanUp q11EdgeS000G004082P01AtanH0 q11EdgeS000G004082P01AtanP6 q11EdgeS000G004082P01AtanSeries
    q11EdgeS000G004082P01AtanDown_exact q11EdgeS000G004082P01AtanUp_exact q11EdgeS000G004082P01AtanH0_exact q11EdgeS000G004082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P01AtanDown = N3.frac (2139022267) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G004082P01AtanUp = N3.frac (4278044535) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082P01AtanH0 = N3.frac (8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed8b86011266c634
  have hBridge7 : q11EdgeS000G004082P01AtanP6 = N3.frac (9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b1a3bf2be92bc6d4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2139022267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2139022267 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2139022267 : Int) * (8737744801351095763234121673514522800840857019301472476703889884050874354457649684365041559960662254342917446887764889117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (18690230693453485522407146193834868418877799487649098413557259227500868405004163383342345653136272206105917872635718947682048968239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanH0) = N3.frac (18690230693453485522407146193834868418877799487649098413557259227500868405004163383342345653136272206105917872635718947682048968239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2139022267 : Int) * (9174526652732890086398394088914470474385190470237521130996793045186859133889980579201916237345559911472432615761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19624516799380628298069718789229230203223975550874258478085164229245428863183002787110455920751009624222082121769834150187 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanP6) = N3.frac (19624516799380628298069718789229230203223975550874258478085164229245428863183002787110455920751009624222082121769834150187) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19624516799380628298069718789229230203223975550874258478085164229245428863183002787110455920751009624222082121769834150187 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (19624516799380628298069718789229230203223975550874258478085164229245428863183002787110455920751009624222082121769834150187 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanP6) / (13 : Rat)) = N3.frac (19624516799380628298069718789229230203223975550874258478085164229245428863183002787110455920751009624222082121769834150187) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((18690230693453485522407146193834868418877799487649098413557259227500868405004163383342345653136272206105917872635718947682048968239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (19624516799380628298069718789229230203223975550874258478085164229245428863183002787110455920751009624222082121769834150187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanH0) - ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanP6) / (13 : Rat))) = N3.frac (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((18690230693453485522407146193834868418877799487649098413557259227500868405004163383342345653136272206105917872635718947682048968239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (19624516799380628298069718789229230203223975550874258478085164229245428863183002787110455920751009624222082121769834150187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (73434082994576700466739686641304671760896773300886713125776659651378373395892726288574366540695780131540518973795073151540695497902050634077656579869116163 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanH0) + ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanP6) / (13 : Rat))) = N3.frac (73434082994576700466739686641304671760896773300886713125776659651378373395892726288574366540695780131540518973795073151540695497902050634077656579869116163) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4278044535 : Int) * 549755813888 - (2139022267 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G004082P01AtanUp - q11EdgeS000G004082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((73434082994576700466739686641304671760896773300886713125776659651378373395892726288574366540695780131540518973795073151540695497902050634077656579869116163 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanH0) + ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P01AtanUp - q11EdgeS000G004082P01AtanDown)) = N3.frac (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P01AtanSeries.lo = N3.frac (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56bf85987211fcaf
  have hBridge52 : q11EdgeS000G004082P01AtanSeries.hi = N3.frac (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aeb7751d51eb87c6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanH0) - ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanP6) / (13 : Rat))) = q11EdgeS000G004082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanH0) + ((q11EdgeS000G004082P01AtanDown * q11EdgeS000G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P01AtanUp - q11EdgeS000G004082P01AtanDown)) = q11EdgeS000G004082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cb0c7d1c5e1d95e2 : q11EdgeS000G004082P01AtanShifted.lo = N3.frac (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76bde76b66217025 : q11EdgeS000G004082P01AtanShifted.hi = N3.frac (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanShifted_exact : atanS q11EdgeS000G004082P01AtanReduced = q11EdgeS000G004082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P01AtanReduced q11EdgeS000G004082P01AtanRatio q11EdgeS000G004082P01AtanIndex q11EdgeS000G004082P01AtanSeries q11EdgeS000G004082P01AtanShifted
    q11EdgeS000G004082P01AtanIndex_exact q11EdgeS000G004082P01AtanRatio_exact q11EdgeS000G004082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P01AtanSeries.lo = N3.frac (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56bf85987211fcaf
  have hBridge5 : q11EdgeS000G004082P01AtanSeries.hi = N3.frac (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aeb7751d51eb87c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P01AtanSeries.lo) = N3.frac (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P01AtanSeries.hi) = N3.frac (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P01AtanShifted.lo = N3.frac (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb0c7d1c5e1d95e2
  have hBridge17 : q11EdgeS000G004082P01AtanShifted.hi = N3.frac (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76bde76b66217025
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P01AtanSeries.lo) = q11EdgeS000G004082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P01AtanSeries.hi) = q11EdgeS000G004082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_42719da7b86ba12d : q11EdgeS000G004082P01AtanPositive.lo = N3.frac (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d28ad9bae0467e03 : q11EdgeS000G004082P01AtanPositive.hi = N3.frac (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P01AtanPositive_exact : atanP q11EdgeS000G004082P01AtanMagnitude = q11EdgeS000G004082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P01AtanMagnitude q11EdgeS000G004082P01AtanReduced q11EdgeS000G004082P01AtanShifted q11EdgeS000G004082P01AtanPositive
    q11EdgeS000G004082P01AtanReduced_exact q11EdgeS000G004082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P01AtanMagnitude = N3.frac (50784843586969037383) (197596657500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197596657500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197596657499999999 rfl
  have hInt7 : (1 : Int) * 197596657500000000 < (50784843586969037383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50587246929469037382 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P01AtanShifted.lo = N3.frac (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb0c7d1c5e1d95e2
  have hBridge24 : q11EdgeS000G004082P01AtanShifted.hi = N3.frac (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76bde76b66217025
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (73434083011742125692445725467303700962072698135169623689295168622380659192563242642961127082482790435800162020779253341038224956926153913432336854725297923 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P01AtanShifted.hi) = N3.frac (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (73434082994576700466739686641168673859477065546781089974567301086070031245325167677321236352587109309518660764480397692009891001206191604973791629208320253 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P01AtanShifted.lo) = N3.frac (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P01AtanPositive.lo = N3.frac (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42719da7b86ba12d
  have hBridge46 : q11EdgeS000G004082P01AtanPositive.hi = N3.frac (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d28ad9bae0467e03
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P01AtanShifted.hi) = q11EdgeS000G004082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P01AtanShifted.lo) = q11EdgeS000G004082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P01AtanValue_exact : atanI q11EdgeS000G004082P01AtanArgument = q11EdgeS000G004082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P01AtanArgument q11EdgeS000G004082P01AtanMagnitude q11EdgeS000G004082P01AtanPositive q11EdgeS000G004082P01AtanValue
    q11EdgeS000G004082P01AtanMagnitude_exact q11EdgeS000G004082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P01AtanArgument = N3.frac (50784843586969037383) (197596657500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197596657500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197596657499999999 rfl
  have hInt7 : (0 : Int) * 197596657500000000 ≤ (50784843586969037383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50784843586969037383 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P01AtanPositive.lo = N3.frac (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42719da7b86ba12d
  have hBridge10 : q11EdgeS000G004082P01AtanPositive.hi = N3.frac (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d28ad9bae0467e03
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722830803231 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 270314608835153489030303227223871201572420884569131755580809268537649697801272732966631255395202440561295136097030198712722908784739309403411610770566225742201263275114496 rfl
  have hInt13 : (564062563503602866071185190547950865247871423791841437729016613188144098246838662580414857596843204869597362046365217351990798393850916446831903291280781375516141839163721 : Int) * 1099511627776 < ((1722830803231 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 89670449594245218329911933649173729608239859971907925674744588092941969335076303470665866940784748791394538430621030287790253620312955074340302132908974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P01AtanPositive.lo) = N3.frac (1722830803231) 1099511627776 := root129_rdn_cert (1722830803231 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722830803233 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 270314610814192276876888523446154848697378730417352806728057701978631346290021851024499475666958754122111449535384454849697283932577418969955817224488767210190240871350271 rfl
  have hInt17 : (564062563503930270576344071963948395648049033726081626788353294511258053442271210820279392217503734252953462473877269533515071617634343992065993479708267766378717321649847 : Int) * 1099511627776 ≤ (1722830803233 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 89670447615206430483326637426890082483282014123686874527496154651960320846327185412797646669028435230578224992266774150815878472474845507796095678986432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G004082P01AtanPositive.hi) = N3.frac (1722830803233) 1099511627776 := root129_rup_cert (1722830803233 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P01AtanValue.lo = N3.frac (1722830803231) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G004082P01AtanValue.hi = N3.frac (1722830803233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722830803231 : Int) * 1099511627776 = (1722830803231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P01AtanPositive.lo) = q11EdgeS000G004082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722830803233 : Int) * 1099511627776 = (1722830803233 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P01AtanPositive.hi) = q11EdgeS000G004082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P01 : EV := ⟨⟨((-159241541075 : Rat) / 274877906944), ((-636966164297 : Rat) / 1099511627776)⟩, ⟨((779243448027 : Rat) / 1099511627776), ((194810862007 : Rat) / 274877906944)⟩, ⟨((1722830803231 : Rat) / 1099511627776), ((1722830803233 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G004082P01AtU_exact : edge q11EdgeS000G004082P01U q11EdgeS000G004082Y = q11EdgeS000G004082P01 := by
  refine q11Edge082_exact q11EdgeS000G004082P01U q11EdgeS000G004082Y q11EdgeS000G004082P01LogArgument q11EdgeS000G004082P01AtanArgument q11EdgeS000G004082P01LogValue q11EdgeS000G004082P01AtanValue q11EdgeS000G004082P01
    q11EdgeS000G004082P01LogArgument_exact q11EdgeS000G004082P01AtanArgument_exact q11EdgeS000G004082P01LogValue_exact q11EdgeS000G004082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P01U = N3.frac (50784843586969037383) (25000297816129022500) := rfl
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
  have hInt17 : 0 < (25000297816129022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000297816129022499 rfl
  have hInt18 : (0 : Int) * 25000297816129022500 ≤ (50784843586969037383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50784843586969037383 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P01LogValue.lo = N3.frac (779243448027) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G004082P01LogValue.hi = N3.frac (194810862007) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (779243448027 : Int) * (1099511627776 : Int) = (779243448027 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.lo) = N3.frac (779243448027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (194810862007 : Int) * (274877906944 : Int) = (194810862007 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.hi) = N3.frac (194810862007) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P01AtanValue.lo = N3.frac (1722830803231) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G004082P01AtanValue.hi = N3.frac (1722830803233) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((779243448027 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320268179749 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.lo) - (1 : Rat)) = N3.frac (-320268179749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50784843586969037383 : Int) * (-320268179749 : Int) * (27488118146696799476210728960000 : Int) = (-16264769414436249578676144556867 : Int) * 25000297816129022500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.lo) - (1 : Rat))) = N3.frac (-16264769414436249578676144556867) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (1722830803231 : Int) * (171800738416854996726317056 : Int) = (2127660050978036252390625 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P01AtanValue.lo) = N3.frac (2127660050978036252390625) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16264769414436249578676144556867 : Int) * 171800738416854996726317056 + (2127660050978036252390625 : Int) * 27488118146696799476210728960000) * (27488118146696799476210728960000 : Int) = (-15924343806279763778293644556867 : Int) * 27488118146696799476210728960000 * 171800738416854996726317056 := rfl
  have hBridge57 : ((q11EdgeS000G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P01AtanValue.lo)) = N3.frac (-15924343806279763778293644556867) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((194810862007 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80067044937 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.hi) - (1 : Rat)) = N3.frac (-80067044937) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6872029536674199869052682240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50784843586969037383 : Int) * (-80067044937 : Int) * (6872029536674199869052682240000 : Int) = (-4066192353596366183772293879871 : Int) * 25000297816129022500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.hi) - (1 : Rat))) = N3.frac (-4066192353596366183772293879871) (6872029536674199869052682240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (1722830803233 : Int) * (171800738416854996726317056 : Int) = (2127660050980506210609375 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P01AtanValue.hi) = N3.frac (2127660050980506210609375) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6872029536674199869052682240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (404237031569070580532510720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4066192353596366183772293879871 : Int) * 171800738416854996726317056 + (2127660050980506210609375 : Int) * 6872029536674199869052682240000) * (404237031569070580532510720000 : Int) = (-234181526562185055020465816463 : Int) * 6872029536674199869052682240000 * 171800738416854996726317056 := rfl
  have hBridge77 : ((q11EdgeS000G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P01AtanValue.hi)) = N3.frac (-234181526562185055020465816463) (404237031569070580532510720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27488118146696799476210728960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-636966164300 : Int) * 27488118146696799476210728960000 ≤ (-15924343806279763778293644556867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19358394727788021721730759262208 rfl
  have hInt80 : (-15924343806279763778293644556867 : Int) * 1099511627776 < ((-636966164300 : Int)+1) * 27488118146696799476210728960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8129723418908777754479969697791 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P01AtanValue.lo))) = N3.frac (-636966164300) 1099511627776 := root129_rdn_cert (-636966164300 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (404237031569070580532510720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-636966164297 : Int)-1) * 404237031569070580532510720000 < (-234181526562185055020465816463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303753001736972752968285683711 rfl
  have hInt84 : (-234181526562185055020465816463 : Int) * 1099511627776 ≤ (-636966164297 : Int) * 404237031569070580532510720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100484029832097827564225036288 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P01AtanValue.hi))) = N3.frac (-636966164297) 1099511627776 := root129_rup_cert (-636966164297 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P01.g.lo = N3.frac (-159241541075) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-636966164300 : Int) * 274877906944 = (-159241541075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P01AtanValue.lo))) = q11EdgeS000G004082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P01.g.hi = N3.frac (-636966164297) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-636966164297 : Int) * 1099511627776 = (-636966164297 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P01AtanValue.hi))) = q11EdgeS000G004082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P01.l.lo = N3.frac (779243448027) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (779243448027 : Int) * 1099511627776 = (779243448027 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.lo) = q11EdgeS000G004082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P01.l.hi = N3.frac (194810862007) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (194810862007 : Int) * 274877906944 = (194810862007 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P01LogValue.hi) = q11EdgeS000G004082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P01.a.lo = N3.frac (1722830803231) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722830803231 : Int) * 1099511627776 = (1722830803231 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G004082P01AtanValue.lo = q11EdgeS000G004082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P01.a.hi = N3.frac (1722830803233) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722830803233 : Int) * 1099511627776 = (1722830803233 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G004082P01AtanValue.hi = q11EdgeS000G004082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P01_exact : edge (q11EdgeS000G004082X - pinnedEdge 1) q11EdgeS000G004082Y = q11EdgeS000G004082P01 := by
  rw [q11EdgeS000G004082P01U_exact]
  exact q11EdgeS000G004082P01AtU_exact

end Li2Lean.P0.Q11Data
end
