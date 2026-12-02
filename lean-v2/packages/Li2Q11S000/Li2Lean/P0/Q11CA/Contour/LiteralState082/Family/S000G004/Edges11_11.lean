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
def q11EdgeS000G004082F02U : Rat := ((245321399616679954141 : Rat) / 50000595632258045000)
def q11EdgeS000G004082F02LogArgument : Rat := ((60182745287643000239771092357345863047881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082F02AtanArgument : Rat := ((245321399616679954141 : Rat) / 395193315000000000)
theorem q11EdgeS000G004082F02U_exact : q11EdgeS000G004082X + frequencyEdge 2 = q11EdgeS000G004082F02U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 2 + (5 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (245321399616679954141 : Int) * 50000595632258045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G004082X + frequencyEdge 2) = N3.frac (245321399616679954141) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082F02U = N3.frac (245321399616679954141) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (245321399616679954141 : Int) * 50000595632258045000 = (245321399616679954141 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X + frequencyEdge 2) = q11EdgeS000G004082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082F02LogArgument_exact : q11EdgeS000G004082F02U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082F02LogArgument := by
  have hBridge1 : q11EdgeS000G004082F02U = N3.frac (245321399616679954141) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245321399616679954141 : Int) * (245321399616679954141 : Int) * (2500059563580582286823785467222025000000 : Int) = (60182589109886779550546092357345863047881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082F02U * q11EdgeS000G004082F02U) = N3.frac (60182589109886779550546092357345863047881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02U ^ 2) = (q11EdgeS000G004082F02U * q11EdgeS000G004082F02U) := pow_two q11EdgeS000G004082F02U
  have hBridge8 : (q11EdgeS000G004082F02U ^ 2) = N3.frac (60182589109886779550546092357345863047881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((60182589109886779550546092357345863047881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (60182745287643000239771092357345863047881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082F02U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (60182745287643000239771092357345863047881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082F02LogArgument = N3.frac (60182745287643000239771092357345863047881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60182745287643000239771092357345863047881 : Int) * 2500059563580582286823785467222025000000 = (60182745287643000239771092357345863047881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082F02U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082F02AtanArgument_exact : q11EdgeS000G004082F02U / q11EdgeS000G004082Y = q11EdgeS000G004082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G004082F02U = N3.frac (245321399616679954141) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (245321399616679954141 : Int) * 10000119126451609 * (395193315000000000 : Int) = (245321399616679954141 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082F02U / q11EdgeS000G004082Y) = N3.frac (245321399616679954141) (395193315000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082F02AtanArgument = N3.frac (245321399616679954141) (395193315000000000) := rfl
  have hInt10 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245321399616679954141 : Int) * 395193315000000000 = (245321399616679954141 : Int) * 395193315000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082F02U / q11EdgeS000G004082Y) = q11EdgeS000G004082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082F02LogK : Int := 5
def q11EdgeS000G004082F02LogDown : Rat := ((413562823157 : Rat) / 549755813888)
def q11EdgeS000G004082F02LogUp : Rat := ((827125646315 : Rat) / 1099511627776)
def q11EdgeS000G004082F02LogY : Rat := ((-136192990731 : Rat) / 963318637045)
theorem q11EdgeS000G004082F02LogK_exact : logRed q11EdgeS000G004082F02LogArgument = q11EdgeS000G004082F02LogK := by
  have hBridge1 : q11EdgeS000G004082F02LogArgument = N3.frac (60182745287643000239771092357345863047881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1011681979508802870138981397963493865479 : Int) * 60182745287643000239771092357345863047881 + (24353739315585017763319756471243625480046 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082F02LogArgument.num = (60182745287643000239771092357345863047881 : Int) ∧ q11EdgeS000G004082F02LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-1011681979508802870138981397963493865479) (24353739315585017763319756471243625480046) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 60182745287643000239771092357345863047881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (60182745287643000239771092357345863047881 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 60182745287643000239771092357345863047881 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80001906034578633178361134951104800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60182745287643000239771092357345863047881 : Int) * 1 * (80001906034578633178361134951104800000000 : Int) = (60182745287643000239771092357345863047881 : Int) * 2500059563580582286823785467222025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082F02LogArgument / pow2z (5 : Int)) = N3.frac (60182745287643000239771092357345863047881) (80001906034578633178361134951104800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80001906034578633178361134951104800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80001906034578633178361134951104799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (60182745287643000239771092357345863047881 : Int) * 3 ≤ (4 : Int) * 80001906034578633178361134951104800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139459388275385531994131262732381610856357 rfl
  have hBridge42 : (q11EdgeS000G004082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80001906034578633178361134951104800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80001906034578633178361134951104799999999 rfl
  have hInt45 : (2 : Int) * 80001906034578633178361134951104800000000 ≤ (60182745287643000239771092357345863047881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20544423793771734362591007169827989143643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 130 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G004082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 60182745287643000239771092357345863047881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G004082F02LogDown_exact : rdn (q11EdgeS000G004082F02LogArgument / pow2z q11EdgeS000G004082F02LogK) = q11EdgeS000G004082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogArgument = N3.frac (60182745287643000239771092357345863047881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80001906034578633178361134951104800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60182745287643000239771092357345863047881 : Int) * 1 * (80001906034578633178361134951104800000000 : Int) = (60182745287643000239771092357345863047881 : Int) * 2500059563580582286823785467222025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F02LogArgument / pow2z q11EdgeS000G004082F02LogK) = N3.frac (60182745287643000239771092357345863047881) (80001906034578633178361134951104800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80001906034578633178361134951104800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827125646314 : Int) * 80001906034578633178361134951104800000000 ≤ (60182745287643000239771092357345863047881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41999731696394265723850462447499737542656 rfl
  have hInt18 : (60182745287643000239771092357345863047881 : Int) * 1099511627776 < ((827125646314 : Int)+1) * 80001906034578633178361134951104800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38002174338184367454510672503605062457343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082F02LogArgument / pow2z q11EdgeS000G004082F02LogK)) = N3.frac (827125646314) 1099511627776 := root129_rdn_cert (827125646314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F02LogDown = N3.frac (413562823157) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827125646314 : Int) * 549755813888 = (413562823157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082F02LogArgument / pow2z q11EdgeS000G004082F02LogK)) = q11EdgeS000G004082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F02LogUp_exact : rup (q11EdgeS000G004082F02LogArgument / pow2z q11EdgeS000G004082F02LogK) = q11EdgeS000G004082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogArgument = N3.frac (60182745287643000239771092357345863047881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80001906034578633178361134951104800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60182745287643000239771092357345863047881 : Int) * 1 * (80001906034578633178361134951104800000000 : Int) = (60182745287643000239771092357345863047881 : Int) * 2500059563580582286823785467222025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F02LogArgument / pow2z q11EdgeS000G004082F02LogK) = N3.frac (60182745287643000239771092357345863047881) (80001906034578633178361134951104800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80001906034578633178361134951104800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827125646315 : Int)-1) * 80001906034578633178361134951104800000000 < (60182745287643000239771092357345863047881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41999731696394265723850462447499737542655 rfl
  have hInt18 : (60182745287643000239771092357345863047881 : Int) * 1099511627776 ≤ (827125646315 : Int) * 80001906034578633178361134951104800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38002174338184367454510672503605062457344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082F02LogArgument / pow2z q11EdgeS000G004082F02LogK)) = N3.frac (827125646315) 1099511627776 := root129_rup_cert (827125646315 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F02LogUp = N3.frac (827125646315) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827125646315 : Int) * 1099511627776 = (827125646315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082F02LogArgument / pow2z q11EdgeS000G004082F02LogK)) = q11EdgeS000G004082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F02LogY_exact : logCoordinate q11EdgeS000G004082F02LogDown = q11EdgeS000G004082F02LogY := by
  have hBridge1 : q11EdgeS000G004082F02LogDown = N3.frac (413562823157) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413562823157 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136192990731 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082F02LogDown - (1 : Rat)) = N3.frac (-136192990731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413562823157 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963318637045 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082F02LogDown + (1 : Rat)) = N3.frac (963318637045) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136192990731 : Int) * 549755813888 * (963318637045 : Int) = (-136192990731 : Int) * 549755813888 * (963318637045 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082F02LogDown - (1 : Rat)) / (q11EdgeS000G004082F02LogDown + (1 : Rat))) = N3.frac (-136192990731) (963318637045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082F02LogDown = ((q11EdgeS000G004082F02LogDown - (1 : Rat)) / (q11EdgeS000G004082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082F02LogDown = N3.frac (-136192990731) (963318637045) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt23 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136192990731 : Int) * 963318637045 = (-136192990731 : Int) * 963318637045 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082F02LogDown = q11EdgeS000G004082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082F02LogH0 : Rat := ((7620987433370153331343527194928224990218075141817686314260173010392891553434866302086648442980355485449240895652161154276 : Rat) / 7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875)
def q11EdgeS000G004082F02LogH1 : Rat := ((8256660845258319968074635528915854825751492684332595704901258178039953935310401117039668332822923 : Rat) / 24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625)
def q11EdgeS000G004082F02LogH2 : Rat := ((1783592670392265090417748841439246738637380452829366472151877417900909856 : Rat) / 8790477372939806590595960145104172397850212416193675306681906488397671875)
def q11EdgeS000G004082F02LogH3 : Rat := ((9622345472180371408104255569697775772080573069447 : Rat) / 66308709433086736420520339183874454761893626248125)
def q11EdgeS000G004082F02LogH4 : Rat := ((10374747537778889176881524 : Rat) / 91870296851345408186870475)
def q11EdgeS000G004082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F02LogP1 : Rat := ((18548530724254251914361 : Rat) / 927982796478236446332025)
def q11EdgeS000G004082F02LogP2 : Rat := ((344047992028603963066386294690684233278038321 : Rat) / 861152070559568005461303106284083828076540600625)
def q11EdgeS000G004082F02LogP3 : Rat := ((6381584750760542556370358064202614632695516988181775149492968227881 : Rat) / 799134306630891508235996376827652036168201128744879573334718771672515625)
def q11EdgeS000G004082F02LogP4 : Rat := ((118369020818914336113282921472403534369223320707697987313097827541216406046290893944499041 : Rat) / 741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625)
def q11EdgeS000G004082F02LogP5 : Rat := ((2195571419459523753865537047309825854318494155609319028880614928349687697224110513438815767745906587659378627801 : Rat) / 688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625)
def q11EdgeS000G004082F02LogP6 : Rat := ((40724623931139496059496609729160212173978027575279900385980388916011722660222006319547009005897842092628172432249687132238133545750161 : Rat) / 638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625)
theorem q11EdgeS000G004082F02LogH6_exact : hsum (q11EdgeS000G004082F02LogY ^ 2) 6 0 = q11EdgeS000G004082F02LogH6 := by
  have hBridge1 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt2 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge6 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge8 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082F02LogH5_exact : hsum (q11EdgeS000G004082F02LogY ^ 2) 5 1 = q11EdgeS000G004082F02LogH5 := by
  have hBridge1 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt2 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge6 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge8 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18548530724254251914361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927982796478236446332025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH6)) = q11EdgeS000G004082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 5 0 q11EdgeS000G004082F02LogH6 q11EdgeS000G004082F02LogH5 q11EdgeS000G004082F02LogH6_exact hBridge32
theorem q11EdgeS000G004082F02LogH4_exact : hsum (q11EdgeS000G004082F02LogY ^ 2) 4 2 = q11EdgeS000G004082F02LogH4 := by
  have hBridge1 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt2 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge6 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge8 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogH4 = N3.frac (10374747537778889176881524) (91870296851345408186870475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10207810761260600909652275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18548530724254251914361 : Int) * (1 : Int) * (10207810761260600909652275 : Int) = (18548530724254251914361 : Int) * 927982796478236446332025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH5) = N3.frac (18548530724254251914361) (10207810761260600909652275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10207810761260600909652275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91870296851345408186870475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10207810761260600909652275 + (18548530724254251914361 : Int) * 9) * (91870296851345408186870475 : Int) = (10374747537778889176881524 : Int) * 9 * 10207810761260600909652275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH5)) = N3.frac (10374747537778889176881524) (91870296851345408186870475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91870296851345408186870475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91870296851345408186870475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10374747537778889176881524 : Int) * 91870296851345408186870475 = (10374747537778889176881524 : Int) * 91870296851345408186870475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH5)) = q11EdgeS000G004082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 4 1 q11EdgeS000G004082F02LogH5 q11EdgeS000G004082F02LogH4 q11EdgeS000G004082F02LogH5_exact hBridge32
theorem q11EdgeS000G004082F02LogH3_exact : hsum (q11EdgeS000G004082F02LogY ^ 2) 3 3 = q11EdgeS000G004082F02LogH3 := by
  have hBridge1 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt2 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge6 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge8 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogH3 = N3.frac (9622345472180371408104255569697775772080573069447) (66308709433086736420520339183874454761893626248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F02LogH4 = N3.frac (10374747537778889176881524) (91870296851345408186870475) := rfl
  have hInt19 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91870296851345408186870475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9472672776155248060074334169124922108841946606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18548530724254251914361 : Int) * (10374747537778889176881524 : Int) * (9472672776155248060074334169124922108841946606875 : Int) = (21381813717874764004274485796121951891232351796 : Int) * 927982796478236446332025 * 91870296851345408186870475 := rfl
  have hBridge23 : ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH4) = N3.frac (21381813717874764004274485796121951891232351796) (9472672776155248060074334169124922108841946606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9472672776155248060074334169124922108841946606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66308709433086736420520339183874454761893626248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9472672776155248060074334169124922108841946606875 + (21381813717874764004274485796121951891232351796 : Int) * 7) * (66308709433086736420520339183874454761893626248125 : Int) = (9622345472180371408104255569697775772080573069447 : Int) * 7 * 9472672776155248060074334169124922108841946606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH4)) = N3.frac (9622345472180371408104255569697775772080573069447) (66308709433086736420520339183874454761893626248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66308709433086736420520339183874454761893626248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66308709433086736420520339183874454761893626248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9622345472180371408104255569697775772080573069447 : Int) * 66308709433086736420520339183874454761893626248125 = (9622345472180371408104255569697775772080573069447 : Int) * 66308709433086736420520339183874454761893626248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH4)) = q11EdgeS000G004082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 3 2 q11EdgeS000G004082F02LogH4 q11EdgeS000G004082F02LogH3 q11EdgeS000G004082F02LogH4_exact hBridge32
theorem q11EdgeS000G004082F02LogH2_exact : hsum (q11EdgeS000G004082F02LogY ^ 2) 2 4 = q11EdgeS000G004082F02LogH2 := by
  have hBridge1 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt2 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge6 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge8 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogH2 = N3.frac (1783592670392265090417748841439246738637380452829366472151877417900909856) (8790477372939806590595960145104172397850212416193675306681906488397671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F02LogH3 = N3.frac (9622345472180371408104255569697775772080573069447) (66308709433086736420520339183874454761893626248125) := rfl
  have hInt19 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66308709433086736420520339183874454761893626248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8790477372939806590595960145104172397850212416193675306681906488397671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18548530724254251914361 : Int) * (9622345472180371408104255569697775772080573069447 : Int) * (8790477372939806590595960145104172397850212416193675306681906488397671875 : Int) = (25497195804303772298556812418412259067337969590631410815496120221375481 : Int) * 927982796478236446332025 * 66308709433086736420520339183874454761893626248125 := rfl
  have hBridge23 : ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH3) = N3.frac (25497195804303772298556812418412259067337969590631410815496120221375481) (8790477372939806590595960145104172397850212416193675306681906488397671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8790477372939806590595960145104172397850212416193675306681906488397671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8790477372939806590595960145104172397850212416193675306681906488397671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8790477372939806590595960145104172397850212416193675306681906488397671875 + (25497195804303772298556812418412259067337969590631410815496120221375481 : Int) * 5) * (8790477372939806590595960145104172397850212416193675306681906488397671875 : Int) = (1783592670392265090417748841439246738637380452829366472151877417900909856 : Int) * 5 * 8790477372939806590595960145104172397850212416193675306681906488397671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH3)) = N3.frac (1783592670392265090417748841439246738637380452829366472151877417900909856) (8790477372939806590595960145104172397850212416193675306681906488397671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8790477372939806590595960145104172397850212416193675306681906488397671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8790477372939806590595960145104172397850212416193675306681906488397671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1783592670392265090417748841439246738637380452829366472151877417900909856 : Int) * 8790477372939806590595960145104172397850212416193675306681906488397671875 = (1783592670392265090417748841439246738637380452829366472151877417900909856 : Int) * 8790477372939806590595960145104172397850212416193675306681906488397671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH3)) = q11EdgeS000G004082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 2 3 q11EdgeS000G004082F02LogH3 q11EdgeS000G004082F02LogH2 q11EdgeS000G004082F02LogH3_exact hBridge32
theorem q11EdgeS000G004082F02LogH1_exact : hsum (q11EdgeS000G004082F02LogY ^ 2) 1 5 = q11EdgeS000G004082F02LogH1 := by
  have hBridge1 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt2 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge6 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge8 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogH1 = N3.frac (8256660845258319968074635528915854825751492684332595704901258178039953935310401117039668332822923) (24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F02LogH2 = N3.frac (1783592670392265090417748841439246738637380452829366472151877417900909856) (8790477372939806590595960145104172397850212416193675306681906488397671875) := rfl
  have hInt19 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8790477372939806590595960145104172397850212416193675306681906488397671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8157411774919343120037274327322663898017951881670718955272585969546033161669765333984393254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18548530724254251914361 : Int) * (1783592670392265090417748841439246738637380452829366472151877417900909856 : Int) * (8157411774919343120037274327322663898017951881670718955272585969546033161669765333984393254296875 : Int) = (33083023446325616012453733864396975911180267553958916542890736164640257880211927685091692842016 : Int) * 927982796478236446332025 * 8790477372939806590595960145104172397850212416193675306681906488397671875 := rfl
  have hBridge23 : ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH2) = N3.frac (33083023446325616012453733864396975911180267553958916542890736164640257880211927685091692842016) (8157411774919343120037274327322663898017951881670718955272585969546033161669765333984393254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8157411774919343120037274327322663898017951881670718955272585969546033161669765333984393254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8157411774919343120037274327322663898017951881670718955272585969546033161669765333984393254296875 + (33083023446325616012453733864396975911180267553958916542890736164640257880211927685091692842016 : Int) * 3) * (24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625 : Int) = (8256660845258319968074635528915854825751492684332595704901258178039953935310401117039668332822923 : Int) * 3 * 8157411774919343120037274327322663898017951881670718955272585969546033161669765333984393254296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH2)) = N3.frac (8256660845258319968074635528915854825751492684332595704901258178039953935310401117039668332822923) (24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8256660845258319968074635528915854825751492684332595704901258178039953935310401117039668332822923 : Int) * 24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625 = (8256660845258319968074635528915854825751492684332595704901258178039953935310401117039668332822923 : Int) * 24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH2)) = q11EdgeS000G004082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 1 4 q11EdgeS000G004082F02LogH2 q11EdgeS000G004082F02LogH1 q11EdgeS000G004082F02LogH2_exact hBridge32
theorem q11EdgeS000G004082F02LogH0_exact : hsum (q11EdgeS000G004082F02LogY ^ 2) 0 6 = q11EdgeS000G004082F02LogH0 := by
  have hBridge1 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt2 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge6 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge8 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F02LogH0 = N3.frac (7620987433370153331343527194928224990218075141817686314260173010392891553434866302086648442980355485449240895652161154276) (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F02LogH1 = N3.frac (8256660845258319968074635528915854825751492684332595704901258178039953935310401117039668332822923) (24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625) := rfl
  have hInt19 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18548530724254251914361 : Int) * (8256660845258319968074635528915854825751492684332595704901258178039953935310401117039668332822923 : Int) * (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 : Int) = (51049642456007009823530505491547790710909810101512153987492091277077912930297949618323711012299324469260996487991232401 : Int) * 927982796478236446332025 * 24472235324758029360111822981967991694053855645012156865817757908638099485009296001953179762890625 := rfl
  have hBridge23 : ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH1) = N3.frac (51049642456007009823530505491547790710909810101512153987492091277077912930297949618323711012299324469260996487991232401) (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 + (51049642456007009823530505491547790710909810101512153987492091277077912930297949618323711012299324469260996487991232401 : Int) * 1) * (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 : Int) = (7620987433370153331343527194928224990218075141817686314260173010392891553434866302086648442980355485449240895652161154276 : Int) * 1 * 7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH1)) = N3.frac (7620987433370153331343527194928224990218075141817686314260173010392891553434866302086648442980355485449240895652161154276) (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7620987433370153331343527194928224990218075141817686314260173010392891553434866302086648442980355485449240895652161154276 : Int) * 7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 = (7620987433370153331343527194928224990218075141817686314260173010392891553434866302086648442980355485449240895652161154276 : Int) * 7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F02LogY ^ 2) * q11EdgeS000G004082F02LogH1)) = q11EdgeS000G004082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 0 5 q11EdgeS000G004082F02LogH1 q11EdgeS000G004082F02LogH0 q11EdgeS000G004082F02LogH1_exact hBridge32
theorem q11EdgeS000G004082F02LogP0_exact : (q11EdgeS000G004082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F02LogP0 := by
  have hBridge1 : q11EdgeS000G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082F02LogP1_exact : (q11EdgeS000G004082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F02LogP1 := by
  have hBridge1 : q11EdgeS000G004082F02LogP1 = N3.frac (18548530724254251914361) (927982796478236446332025) := rfl
  have hBridge2 : q11EdgeS000G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt4 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge8 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge10 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18548530724254251914361 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 1 * 927982796478236446332025 := rfl
  have hBridge15 : (q11EdgeS000G004082F02LogP0 * (q11EdgeS000G004082F02LogY ^ 2)) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18548530724254251914361 : Int) * 927982796478236446332025 = (18548530724254251914361 : Int) * 927982796478236446332025 := rfl
  have hBridge19 : (q11EdgeS000G004082F02LogP0 * (q11EdgeS000G004082F02LogY ^ 2)) = q11EdgeS000G004082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 0 q11EdgeS000G004082F02LogP0 q11EdgeS000G004082F02LogP1 q11EdgeS000G004082F02LogP0_exact hBridge19
theorem q11EdgeS000G004082F02LogP2_exact : (q11EdgeS000G004082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F02LogP2 := by
  have hBridge1 : q11EdgeS000G004082F02LogP2 = N3.frac (344047992028603963066386294690684233278038321) (861152070559568005461303106284083828076540600625) := rfl
  have hBridge2 : q11EdgeS000G004082F02LogP1 = N3.frac (18548530724254251914361) (927982796478236446332025) := rfl
  have hBridge3 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt4 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge8 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge10 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge9.trans hBridge8
  have hInt11 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861152070559568005461303106284083828076540600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18548530724254251914361 : Int) * (18548530724254251914361 : Int) * (861152070559568005461303106284083828076540600625 : Int) = (344047992028603963066386294690684233278038321 : Int) * 927982796478236446332025 * 927982796478236446332025 := rfl
  have hBridge15 : (q11EdgeS000G004082F02LogP1 * (q11EdgeS000G004082F02LogY ^ 2)) = N3.frac (344047992028603963066386294690684233278038321) (861152070559568005461303106284083828076540600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861152070559568005461303106284083828076540600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861152070559568005461303106284083828076540600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344047992028603963066386294690684233278038321 : Int) * 861152070559568005461303106284083828076540600625 = (344047992028603963066386294690684233278038321 : Int) * 861152070559568005461303106284083828076540600625 := rfl
  have hBridge19 : (q11EdgeS000G004082F02LogP1 * (q11EdgeS000G004082F02LogY ^ 2)) = q11EdgeS000G004082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 1 q11EdgeS000G004082F02LogP1 q11EdgeS000G004082F02LogP2 q11EdgeS000G004082F02LogP1_exact hBridge19
theorem q11EdgeS000G004082F02LogP3_exact : (q11EdgeS000G004082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F02LogP3 := by
  have hBridge1 : q11EdgeS000G004082F02LogP3 = N3.frac (6381584750760542556370358064202614632695516988181775149492968227881) (799134306630891508235996376827652036168201128744879573334718771672515625) := rfl
  have hBridge2 : q11EdgeS000G004082F02LogP2 = N3.frac (344047992028603963066386294690684233278038321) (861152070559568005461303106284083828076540600625) := rfl
  have hBridge3 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt4 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge8 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge10 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge9.trans hBridge8
  have hInt11 : (861152070559568005461303106284083828076540600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (799134306630891508235996376827652036168201128744879573334718771672515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344047992028603963066386294690684233278038321 : Int) * (18548530724254251914361 : Int) * (799134306630891508235996376827652036168201128744879573334718771672515625 : Int) = (6381584750760542556370358064202614632695516988181775149492968227881 : Int) * 861152070559568005461303106284083828076540600625 * 927982796478236446332025 := rfl
  have hBridge15 : (q11EdgeS000G004082F02LogP2 * (q11EdgeS000G004082F02LogY ^ 2)) = N3.frac (6381584750760542556370358064202614632695516988181775149492968227881) (799134306630891508235996376827652036168201128744879573334718771672515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (799134306630891508235996376827652036168201128744879573334718771672515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (799134306630891508235996376827652036168201128744879573334718771672515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6381584750760542556370358064202614632695516988181775149492968227881 : Int) * 799134306630891508235996376827652036168201128744879573334718771672515625 = (6381584750760542556370358064202614632695516988181775149492968227881 : Int) * 799134306630891508235996376827652036168201128744879573334718771672515625 := rfl
  have hBridge19 : (q11EdgeS000G004082F02LogP2 * (q11EdgeS000G004082F02LogY ^ 2)) = q11EdgeS000G004082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 2 q11EdgeS000G004082F02LogP2 q11EdgeS000G004082F02LogP3 q11EdgeS000G004082F02LogP2_exact hBridge19
theorem q11EdgeS000G004082F02LogP4_exact : (q11EdgeS000G004082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F02LogP4 := by
  have hBridge1 : q11EdgeS000G004082F02LogP4 = N3.frac (118369020818914336113282921472403534369223320707697987313097827541216406046290893944499041) (741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625) := rfl
  have hBridge2 : q11EdgeS000G004082F02LogP3 = N3.frac (6381584750760542556370358064202614632695516988181775149492968227881) (799134306630891508235996376827652036168201128744879573334718771672515625) := rfl
  have hBridge3 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt4 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge8 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge10 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge9.trans hBridge8
  have hInt11 : (799134306630891508235996376827652036168201128744879573334718771672515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6381584750760542556370358064202614632695516988181775149492968227881 : Int) * (18548530724254251914361 : Int) * (741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625 : Int) = (118369020818914336113282921472403534369223320707697987313097827541216406046290893944499041 : Int) * 799134306630891508235996376827652036168201128744879573334718771672515625 * 927982796478236446332025 := rfl
  have hBridge15 : (q11EdgeS000G004082F02LogP3 * (q11EdgeS000G004082F02LogY ^ 2)) = N3.frac (118369020818914336113282921472403534369223320707697987313097827541216406046290893944499041) (741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118369020818914336113282921472403534369223320707697987313097827541216406046290893944499041 : Int) * 741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625 = (118369020818914336113282921472403534369223320707697987313097827541216406046290893944499041 : Int) * 741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625 := rfl
  have hBridge19 : (q11EdgeS000G004082F02LogP3 * (q11EdgeS000G004082F02LogY ^ 2)) = q11EdgeS000G004082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 3 q11EdgeS000G004082F02LogP3 q11EdgeS000G004082F02LogP4 q11EdgeS000G004082F02LogP3_exact hBridge19
theorem q11EdgeS000G004082F02LogP5_exact : (q11EdgeS000G004082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F02LogP5 := by
  have hBridge1 : q11EdgeS000G004082F02LogP5 = N3.frac (2195571419459523753865537047309825854318494155609319028880614928349687697224110513438815767745906587659378627801) (688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625) := rfl
  have hBridge2 : q11EdgeS000G004082F02LogP4 = N3.frac (118369020818914336113282921472403534369223320707697987313097827541216406046290893944499041) (741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625) := rfl
  have hBridge3 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt4 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge8 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge10 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge9.trans hBridge8
  have hInt11 : (741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118369020818914336113282921472403534369223320707697987313097827541216406046290893944499041 : Int) * (18548530724254251914361 : Int) * (688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625 : Int) = (2195571419459523753865537047309825854318494155609319028880614928349687697224110513438815767745906587659378627801 : Int) * 741582888629031192730661302483878536183450171060974450479325997231457560151796848544035750390625 * 927982796478236446332025 := rfl
  have hBridge15 : (q11EdgeS000G004082F02LogP4 * (q11EdgeS000G004082F02LogY ^ 2)) = N3.frac (2195571419459523753865537047309825854318494155609319028880614928349687697224110513438815767745906587659378627801) (688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2195571419459523753865537047309825854318494155609319028880614928349687697224110513438815767745906587659378627801 : Int) * 688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625 = (2195571419459523753865537047309825854318494155609319028880614928349687697224110513438815767745906587659378627801 : Int) * 688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625 := rfl
  have hBridge19 : (q11EdgeS000G004082F02LogP4 * (q11EdgeS000G004082F02LogY ^ 2)) = q11EdgeS000G004082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 4 q11EdgeS000G004082F02LogP4 q11EdgeS000G004082F02LogP5 q11EdgeS000G004082F02LogP4_exact hBridge19
theorem q11EdgeS000G004082F02LogP6_exact : (q11EdgeS000G004082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F02LogP6 := by
  have hBridge1 : q11EdgeS000G004082F02LogP6 = N3.frac (40724623931139496059496609729160212173978027575279900385980388916011722660222006319547009005897842092628172432249687132238133545750161) (638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625) := rfl
  have hBridge2 : q11EdgeS000G004082F02LogP5 = N3.frac (2195571419459523753865537047309825854318494155609319028880614928349687697224110513438815767745906587659378627801) (688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625) := rfl
  have hBridge3 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hInt4 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge8 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge10 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge9.trans hBridge8
  have hInt11 : (688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2195571419459523753865537047309825854318494155609319028880614928349687697224110513438815767745906587659378627801 : Int) * (18548530724254251914361 : Int) * (638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625 : Int) = (40724623931139496059496609729160212173978027575279900385980388916011722660222006319547009005897842092628172432249687132238133545750161 : Int) * 688176162810376938319999699039697927227924121065106741842970992646892149136778941133484066542550560089089081742197265625 * 927982796478236446332025 := rfl
  have hBridge15 : (q11EdgeS000G004082F02LogP5 * (q11EdgeS000G004082F02LogY ^ 2)) = N3.frac (40724623931139496059496609729160212173978027575279900385980388916011722660222006319547009005897842092628172432249687132238133545750161) (638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40724623931139496059496609729160212173978027575279900385980388916011722660222006319547009005897842092628172432249687132238133545750161 : Int) * 638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625 = (40724623931139496059496609729160212173978027575279900385980388916011722660222006319547009005897842092628172432249687132238133545750161 : Int) * 638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625 := rfl
  have hBridge19 : (q11EdgeS000G004082F02LogP5 * (q11EdgeS000G004082F02LogY ^ 2)) = q11EdgeS000G004082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02LogY ^ 2) 5 q11EdgeS000G004082F02LogP5 q11EdgeS000G004082F02LogP6 q11EdgeS000G004082F02LogP5_exact hBridge19
def q11EdgeS000G004082F02LogPositive : QI := ⟨((437203087173 : Rat) / 137438953472), ((3497624697427 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F02LogPositive_exact : logPos q11EdgeS000G004082F02LogArgument q11EdgeS000G004082F02LogK = q11EdgeS000G004082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082F02LogArgument q11EdgeS000G004082F02LogK q11EdgeS000G004082F02LogDown q11EdgeS000G004082F02LogUp q11EdgeS000G004082F02LogY q11EdgeS000G004082F02LogH0 q11EdgeS000G004082F02LogP6 q11EdgeS000G004082F02LogPositive
    q11EdgeS000G004082F02LogDown_exact q11EdgeS000G004082F02LogUp_exact q11EdgeS000G004082F02LogY_exact q11EdgeS000G004082F02LogH0_exact q11EdgeS000G004082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F02LogDown = N3.frac (413562823157) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G004082F02LogUp = N3.frac (827125646315) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082F02LogY = N3.frac (-136192990731) (963318637045) := rfl
  have hBridge7 : q11EdgeS000G004082F02LogH0 = N3.frac (7620987433370153331343527194928224990218075141817686314260173010392891553434866302086648442980355485449240895652161154276) (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875) := rfl
  have hBridge8 : q11EdgeS000G004082F02LogP6 = N3.frac (40724623931139496059496609729160212173978027575279900385980388916011722660222006319547009005897842092628172432249687132238133545750161) (638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413562823157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413562823156 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963318637045 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963318637044 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136192990731 : Int) * 1 < (0 : Int) * 963318637045 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136192990730 rfl
  have hBridge16 : q11EdgeS000G004082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082F02LogY) = N3.frac (136192990731) (963318637045) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136192990731) (963318637045))
  have hInt18 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136192990731 : Int) * (7620987433370153331343527194928224990218075141817686314260173010392891553434866302086648442980355485449240895652161154276 : Int) * (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 : Int) = (-1037925070874048772747717771035706176303052873458237662689901295926895446005242937492311157353679136644873470672540922284429529015756 : Int) * 963318637045 * 7569937790914146321519996689436677199507165331716174160272680919115813640504568352468324731968056160979979899164169921875 := rfl
  have hBridge22 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0) = N3.frac (-1037925070874048772747717771035706176303052873458237662689901295926895446005242937492311157353679136644873470672540922284429529015756) (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1037925070874048772747717771035706176303052873458237662689901295926895446005242937492311157353679136644873470672540922284429529015756 : Int) * (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 : Int) = (-2075850141748097545495435542071412352606105746916475325379802591853790892010485874984622314707358273289746941345081844568859058031512 : Int) * 1 * 7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) = N3.frac (-2075850141748097545495435542071412352606105746916475325379802591853790892010485874984622314707358273289746941345081844568859058031512) (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615190347953592965819921117143646629695382010913671422272509360197533404332230833361017384539881616587494756680433163769685955413162721144265112950439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136192990731 : Int) * (40724623931139496059496609729160212173978027575279900385980388916011722660222006319547009005897842092628172432249687132238133545750161 : Int) * (615190347953592965819921117143646629695382010913671422272509360197533404332230833361017384539881616587494756680433163769685955413162721144265112950439453125 : Int) = (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691 : Int) * 963318637045 * 638615640034435731588956592793650667239886204846545020237592303829622420831351386409029447804065781233620829994302525281613898408871015869140625 := rfl
  have hBridge32 : ((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) = N3.frac (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691) (615190347953592965819921117143646629695382010913671422272509360197533404332230833361017384539881616587494756680433163769685955413162721144265112950439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963318637045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136192990731 : Int) * (-136192990731 : Int) * (927982796478236446332025 : Int) = (18548530724254251914361 : Int) * 963318637045 * 963318637045 := rfl
  have hBridge37 : (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) = N3.frac (18548530724254251914361) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082F02LogY ^ 2) = (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogY) := pow_two q11EdgeS000G004082F02LogY
  have hBridge39 : (q11EdgeS000G004082F02LogY ^ 2) = N3.frac (18548530724254251914361) (927982796478236446332025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927982796478236446332025 - (18548530724254251914361 : Int) * 1) * (927982796478236446332025 : Int) = (909434265753982194417664 : Int) * 1 * 927982796478236446332025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2)) = N3.frac (909434265753982194417664) (927982796478236446332025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (615190347953592965819921117143646629695382010913671422272509360197533404332230833361017384539881616587494756680433163769685955413162721144265112950439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927982796478236446332025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (602893916259398840716368206615253707931813176639482116282381720919392738714755220551361284818537690006378888221134054228353579671574915885249331200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909434265753982194417664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691 : Int) * 927982796478236446332025 * (602893916259398840716368206615253707931813176639482116282381720919392738714755220551361284818537690006378888221134054228353579671574915885249331200000000000 : Int) = (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691 : Int) * 615190347953592965819921117143646629695382010913671422272509360197533404332230833361017384539881616587494756680433163769685955413162721144265112950439453125 * (909434265753982194417664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))) = N3.frac (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691) (602893916259398840716368206615253707931813176639482116282381720919392738714755220551361284818537690006378888221134054228353579671574915885249331200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (602893916259398840716368206615253707931813176639482116282381720919392738714755220551361284818537690006378888221134054228353579671574915885249331200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691 : Int) * (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) = (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691 : Int) * 1 * 602893916259398840716368206615253707931813176639482116282381720919392738714755220551361284818537690006378888221134054228353579671574915885249331200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2)))) = N3.frac (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691) (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G004082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G004082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G004082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827125646315 : Int) * 549755813888 - (413562823157 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G004082F02LogUp - q11EdgeS000G004082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827125646314 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413562823157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (827125646314 : Int) = (1 : Int) * 1099511627776 * (413562823157 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082F02LogUp - q11EdgeS000G004082F02LogDown) / q11EdgeS000G004082F02LogDown) = N3.frac (1) (827125646314) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (60289391625939884071636820661525370793181317663948211628238172091939273871475522055136128481853769000637888822113405422835357967157491588524933120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2075850141748097545495435542071412352606105746916475325379802591853790892010485874984622314707358273289746941345081844568859058031512 : Int) * 301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 - (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691 : Int) * 7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375) * (60289391625939884071636820661525370793181317663948211628238172091939273871475522055136128481853769000637888822113405422835357967157491588524933120000000000 : Int) = (-17162265905436381225855382427822826473607006375765174315813242186731481532647125097339526321325765871194711802192221166987766328625057643565860991130237247 : Int) * 7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 * 301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) = N3.frac (-17162265905436381225855382427822826473607006375765174315813242186731481532647125097339526321325765871194711802192221166987766328625057643565860991130237247) (60289391625939884071636820661525370793181317663948211628238172091939273871475522055136128481853769000637888822113405422835357967157491588524933120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (60289391625939884071636820661525370793181317663948211628238172091939273871475522055136128481853769000637888822113405422835357967157491588524933120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17162265905436381225855382427822826473607006375765174315813242186731481532647125097339526321325765871194711802192221166987766328625057643565860991130237247 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 60289391625939884071636820661525370793181317663948211628238172091939273871475522055136128481853769000637888822113405422835357967157491588524933120000000000) * (588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 : Int) = (1872898859477897035994165080569886196679421614662130045220561421024108044693503242754647040847376717663657403836562983520967733635441729302468911381675911772345273 : Int) * 60289391625939884071636820661525370793181317663948211628238172091939273871475522055136128481853769000637888822113405422835357967157491588524933120000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) + ((q11EdgeS000G004082F02LogK : Rat) * L2.lo)) = N3.frac (1872898859477897035994165080569886196679421614662130045220561421024108044693503242754647040847376717663657403836562983520967733635441729302468911381675911772345273) (588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2075850141748097545495435542071412352606105746916475325379802591853790892010485874984622314707358273289746941345081844568859058031512 : Int) * 301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 + (5546408329577142169099032793369441197024582868957757877998430429986159681750958369080289221659018332454210331494851365078558093281091841514757691 : Int) * 7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375) * (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) = (-85811329516089089470122627800916066781296149484776705841150695177660546803263306123195714868468250912655522346052685171949128912968172031267121272621670853 : Int) * 7292262155258853619056343563581052028662870053060300202855726368550823482677080391395827742333932801473249347994324703839409130859375 * 301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) = N3.frac (-85811329516089089470122627800916066781296149484776705841150695177660546803263306123195714868468250912655522346052685171949128912968172031267121272621670853) (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827125646314 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-85811329516089089470122627800916066781296149484776705841150695177660546803263306123195714868468250912655522346052685171949128912968172031267121272621670853 : Int) * 827125646314 + (1 : Int) * 301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000) * (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) = (-85811329515724638241372719429037687284721072072606448602024681806463950316755662431303736595772303742396045911511428251879439338607792128977610872621670853 : Int) * 301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 * 827125646314 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) + ((q11EdgeS000G004082F02LogUp - q11EdgeS000G004082F02LogDown) / q11EdgeS000G004082F02LogDown)) = N3.frac (-85811329515724638241372719429037687284721072072606448602024681806463950316755662431303736595772303742396045911511428251879439338607792128977610872621670853) (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-85811329515724638241372719429037687284721072072606448602024681806463950316755662431303736595772303742396045911511428251879439338607792128977610872621670853 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000) * (588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 : Int) = (1872898859500274512340671774907239599384704584042515899218356464127217737344256987593889964397461509978024427882453651114864881145344719975169259100833045896784967 : Int) * 301446958129699420358184103307626853965906588319741058141190860459696369357377610275680642409268845003189444110567027114176789835787457942624665600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) + ((q11EdgeS000G004082F02LogUp - q11EdgeS000G004082F02LogDown) / q11EdgeS000G004082F02LogDown)) + ((q11EdgeS000G004082F02LogK : Rat) * L2.hi)) = N3.frac (1872898859500274512340671774907239599384704584042515899218356464127217737344256987593889964397461509978024427882453651114864881145344719975169259100833045896784967) (588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497624697384 : Int) * 588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 ≤ (1872898859477897035994165080569886196679421614662130045220561421024108044693503242754647040847376717663657403836562983520967733635441729302468911381675911772345273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377444302602369513153432616002062717938499294944584668687351639682038577521063802187493700313486324532812759741145531448679294069529391139075771700312257329102848 rfl
  have hInt115 : (1872898859477897035994165080569886196679421614662130045220561421024108044693503242754647040847376717663657403836562983520967733635441729302468911381675911772345273 : Int) * 1099511627776 < ((3497624697384 : Int)+1) * 588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211319287494699667233645710770645981213662010367409585494661759653305893880064342882195054392116888364041623287305693383697248578492987655113028299687742670897151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) + ((q11EdgeS000G004082F02LogK : Rat) * L2.lo))) = N3.frac (3497624697384) 1099511627776 := root129_rdn_cert (3497624697384 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497624697427 : Int)-1) * 588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 < (1872898859500274512340671774907239599384704584042515899218356464127217737344256987593889964397461509978024427882453651114864881145344719975169259100833045896784967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253668961791976839040464379806417011666540927920330950167009241510885040197428025303420663070732302659109922439380070625486857243894047954815611586156751216443391 rfl
  have hInt119 : (1872898859500274512340671774907239599384704584042515899218356464127217737344256987593889964397461509978024427882453651114864881145344719975169259100833045896784967 : Int) * 1099511627776 ≤ (3497624697427 : Int) * 588763590097069180387078326772708699152161305311994254182013399335344471401128145069688754705603212896854383028451224832376542648022378794188800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335094628305092341346613946966291687485620377391663304015004157824459431203700119766268091634870910237744460589071154206889685404128330839373188413843248783556608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) + ((q11EdgeS000G004082F02LogUp - q11EdgeS000G004082F02LogDown) / q11EdgeS000G004082F02LogDown)) + ((q11EdgeS000G004082F02LogK : Rat) * L2.hi))) = N3.frac (3497624697427) 1099511627776 := root129_rup_cert (3497624697427 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082F02LogPositive.lo = N3.frac (437203087173) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G004082F02LogPositive.hi = N3.frac (3497624697427) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497624697384 : Int) * 137438953472 = (437203087173 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) + ((q11EdgeS000G004082F02LogK : Rat) * L2.lo))) = q11EdgeS000G004082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497624697427 : Int) * 1099511627776 = (3497624697427 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082F02LogY * q11EdgeS000G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F02LogY) * q11EdgeS000G004082F02LogP6) / ((1 : Rat) - (q11EdgeS000G004082F02LogY ^ 2))))) + ((q11EdgeS000G004082F02LogUp - q11EdgeS000G004082F02LogDown) / q11EdgeS000G004082F02LogDown)) + ((q11EdgeS000G004082F02LogK : Rat) * L2.hi))) = q11EdgeS000G004082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082F02LogValue : QI := ⟨((437203087173 : Rat) / 137438953472), ((3497624697427 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F02LogValue_exact : logI q11EdgeS000G004082F02LogArgument = q11EdgeS000G004082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082F02LogArgument q11EdgeS000G004082F02LogK q11EdgeS000G004082F02LogPositive q11EdgeS000G004082F02LogValue q11EdgeS000G004082F02LogK_exact q11EdgeS000G004082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F02LogArgument = N3.frac (60182745287643000239771092357345863047881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (60182745287643000239771092357345863047881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60182745287643000239771092357345863047880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F02LogPositive.lo = N3.frac (437203087173) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G004082F02LogPositive.hi = N3.frac (3497624697427) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082F02LogValue.lo = N3.frac (437203087173) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G004082F02LogValue.hi = N3.frac (3497624697427) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (437203087173 : Int) * 137438953472 = (437203087173 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G004082F02LogPositive.lo = q11EdgeS000G004082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497624697427 : Int) * 1099511627776 = (3497624697427 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082F02LogPositive.hi = q11EdgeS000G004082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082F02AtanMagnitude : Rat := ((245321399616679954141 : Rat) / 395193315000000000)
def q11EdgeS000G004082F02AtanReduced : Rat := ((395193315000000000 : Rat) / 245321399616679954141)
def q11EdgeS000G004082F02AtanRatio : Rat := ((395193315000000000 : Rat) / 245321399616679954141)
def q11EdgeS000G004082F02AtanDown : Rat := ((1771226015 : Rat) / 1099511627776)
def q11EdgeS000G004082F02AtanUp : Rat := ((55350813 : Rat) / 34359738368)
def q11EdgeS000G004082F02AtanIndex : Nat := 0
theorem q11EdgeS000G004082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082F02AtanArgument = q11EdgeS000G004082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082F02AtanArgument = N3.frac (245321399616679954141) (395193315000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (0 : Int) * 395193315000000000 ≤ (245321399616679954141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245321399616679954141 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082F02AtanMagnitude = N3.frac (245321399616679954141) (395193315000000000) := rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (245321399616679954141 : Int) * 395193315000000000 = (245321399616679954141 : Int) * 395193315000000000 := rfl
  have hBridge11 : q11EdgeS000G004082F02AtanArgument = q11EdgeS000G004082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082F02AtanMagnitude = q11EdgeS000G004082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G004082F02AtanMagnitude = N3.frac (245321399616679954141) (395193315000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (1 : Int) * 395193315000000000 < (245321399616679954141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244926206301679954140 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 395193315000000000 * (245321399616679954141 : Int) = (395193315000000000 : Int) * 1 * (245321399616679954141 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082F02AtanMagnitude) = N3.frac (395193315000000000) (245321399616679954141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082F02AtanReduced = N3.frac (395193315000000000) (245321399616679954141) := rfl
  have hInt14 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (395193315000000000 : Int) * 245321399616679954141 = (395193315000000000 : Int) * 245321399616679954141 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082F02AtanMagnitude) = q11EdgeS000G004082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082F02AtanIndex_exact : atIdx q11EdgeS000G004082F02AtanReduced = q11EdgeS000G004082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G004082F02AtanReduced = N3.frac (395193315000000000) (245321399616679954141) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (245321399616679954141 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245321399616679954140 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (395193315000000000 : Int) * 8 < (1 : Int) * 245321399616679954141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242159853096679954140 rfl
  have hBridge13 : q11EdgeS000G004082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082F02AtanIndex]
theorem q11EdgeS000G004082F02AtanRatio_exact : (q11EdgeS000G004082F02AtanReduced - (q11EdgeS000G004082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082F02AtanReduced * ((q11EdgeS000G004082F02AtanIndex : Rat) / 4)) = q11EdgeS000G004082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G004082F02AtanReduced = N3.frac (395193315000000000) (245321399616679954141) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((395193315000000000 : Int) * 1 - (0 : Int) * 245321399616679954141) * (245321399616679954141 : Int) = (395193315000000000 : Int) * 245321399616679954141 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082F02AtanReduced - ((q11EdgeS000G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (395193315000000000) (245321399616679954141) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395193315000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 245321399616679954141 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082F02AtanReduced * ((q11EdgeS000G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082F02AtanReduced * ((q11EdgeS000G004082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395193315000000000 : Int) * 1 * (245321399616679954141 : Int) = (395193315000000000 : Int) * 245321399616679954141 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F02AtanReduced - ((q11EdgeS000G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F02AtanReduced * ((q11EdgeS000G004082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395193315000000000) (245321399616679954141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082F02AtanRatio = N3.frac (395193315000000000) (245321399616679954141) := rfl
  have hInt35 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (245321399616679954141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395193315000000000 : Int) * 245321399616679954141 = (395193315000000000 : Int) * 245321399616679954141 := rfl
  have hBridge38 : ((q11EdgeS000G004082F02AtanReduced - ((q11EdgeS000G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F02AtanReduced * ((q11EdgeS000G004082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082F02AtanDown_exact : rdn q11EdgeS000G004082F02AtanRatio = q11EdgeS000G004082F02AtanDown := by
  have hBridge1 : q11EdgeS000G004082F02AtanRatio = N3.frac (395193315000000000) (245321399616679954141) := rfl
  have hInt2 : 0 < (245321399616679954141 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1771226015 : Int) * 245321399616679954141 ≤ (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24568954736453821885 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 < ((1771226015 : Int)+1) * 245321399616679954141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220752444880226132255 rfl
  have hBridge5 : (rdn q11EdgeS000G004082F02AtanRatio) = N3.frac (1771226015) 1099511627776 := root129_rdn_cert (1771226015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1771226015 : Int) * 1099511627776 = (1771226015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082F02AtanRatio) = q11EdgeS000G004082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082F02AtanUp_exact : rup q11EdgeS000G004082F02AtanRatio = q11EdgeS000G004082F02AtanUp := by
  have hBridge1 : q11EdgeS000G004082F02AtanRatio = N3.frac (395193315000000000) (245321399616679954141) := rfl
  have hInt2 : 0 < (245321399616679954141 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1771226016 : Int)-1) * 245321399616679954141 < (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24568954736453821884 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 ≤ (1771226016 : Int) * 245321399616679954141 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220752444880226132256 rfl
  have hBridge5 : (rup q11EdgeS000G004082F02AtanRatio) = N3.frac (1771226016) 1099511627776 := root129_rup_cert (1771226016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F02AtanUp = N3.frac (55350813) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1771226016 : Int) * 34359738368 = (55350813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082F02AtanRatio) = q11EdgeS000G004082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082F02AtanH0 : Rat := ((1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G004082F02AtanH1 : Rat := ((493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G004082F02AtanH2 : Rat := ((1224422746279555152735462863925965928532781571169731803887824509701884005893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G004082F02AtanH3 : Rat := ((144688370059067114487145226353779229976345098884799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G004082F02AtanH4 : Rat := ((13298155780586555006745911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F02AtanP1 : Rat := ((3137241596212780225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082F02AtanP2 : Rat := ((9842284833007713161397753624151050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082F02AtanP3 : Rat := ((30877625379885955100055162803864101538493223485973890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082F02AtanP4 : Rat := ((96870570734053668151879242643364083931546370279104846493025246291312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082F02AtanP5 : Rat := ((303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082F02AtanP6 : Rat := ((953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082F02AtanH6_exact : hsum (-q11EdgeS000G004082F02AtanDown ^ 2) 6 0 = q11EdgeS000G004082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge8 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (-3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082F02AtanH5_exact : hsum (-q11EdgeS000G004082F02AtanDown ^ 2) 5 1 = q11EdgeS000G004082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge8 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (-3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3137241596212780225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH6)) = q11EdgeS000G004082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F02AtanDown ^ 2) 5 0 q11EdgeS000G004082F02AtanH6 q11EdgeS000G004082F02AtanH5 q11EdgeS000G004082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ba13547ae2dded65 : q11EdgeS000G004082F02AtanH4 = N3.frac (13298155780586555006745911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanH4_exact : hsum (-q11EdgeS000G004082F02AtanDown ^ 2) 4 2 = q11EdgeS000G004082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge8 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (-3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F02AtanH4 = N3.frac (13298155780586555006745911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ba13547ae2dded65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3137241596212780225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3137241596212780225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH5) = N3.frac (-3137241596212780225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3137241596212780225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298155780586555006745911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH5)) = N3.frac (13298155780586555006745911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298155780586555006745911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298155780586555006745911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH5)) = q11EdgeS000G004082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F02AtanDown ^ 2) 4 1 q11EdgeS000G004082F02AtanH5 q11EdgeS000G004082F02AtanH4 q11EdgeS000G004082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_990dd1c0885536a0 : q11EdgeS000G004082F02AtanH3 = N3.frac (144688370059067114487145226353779229976345098884799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanH3_exact : hsum (-q11EdgeS000G004082F02AtanDown ^ 2) 3 3 = q11EdgeS000G004082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge8 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (-3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F02AtanH3 = N3.frac (144688370059067114487145226353779229976345098884799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_990dd1c0885536a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F02AtanH4 = N3.frac (13298155780586555006745911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ba13547ae2dded65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3137241596212780225 : Int) * (13298155780586555006745911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41719527467773574224583590398424227460409975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH4) = N3.frac (-41719527467773574224583590398424227460409975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41719527467773574224583590398424227460409975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688370059067114487145226353779229976345098884799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH4)) = N3.frac (144688370059067114487145226353779229976345098884799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688370059067114487145226353779229976345098884799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688370059067114487145226353779229976345098884799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH4)) = q11EdgeS000G004082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F02AtanDown ^ 2) 3 2 q11EdgeS000G004082F02AtanH4 q11EdgeS000G004082F02AtanH3 q11EdgeS000G004082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_62166b29cd3db2dc : q11EdgeS000G004082F02AtanH2 = N3.frac (1224422746279555152735462863925965928532781571169731803887824509701884005893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanH2_exact : hsum (-q11EdgeS000G004082F02AtanDown ^ 2) 2 4 = q11EdgeS000G004082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge8 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (-3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F02AtanH2 = N3.frac (1224422746279555152735462863925965928532781571169731803887824509701884005893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62166b29cd3db2dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F02AtanH3 = N3.frac (144688370059067114487145226353779229976345098884799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_990dd1c0885536a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3137241596212780225 : Int) * (144688370059067114487145226353779229976345098884799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-453922373037533152460817775320587132953873014426818089717558780299775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH3) = N3.frac (-453922373037533152460817775320587132953873014426818089717558780299775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-453922373037533152460817775320587132953873014426818089717558780299775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224422746279555152735462863925965928532781571169731803887824509701884005893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH3)) = N3.frac (1224422746279555152735462863925965928532781571169731803887824509701884005893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224422746279555152735462863925965928532781571169731803887824509701884005893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224422746279555152735462863925965928532781571169731803887824509701884005893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH3)) = q11EdgeS000G004082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F02AtanDown ^ 2) 2 3 q11EdgeS000G004082F02AtanH3 q11EdgeS000G004082F02AtanH2 q11EdgeS000G004082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f5107f574aa50e8 : q11EdgeS000G004082F02AtanH1 = N3.frac (493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanH1_exact : hsum (-q11EdgeS000G004082F02AtanDown ^ 2) 1 5 = q11EdgeS000G004082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge8 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (-3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F02AtanH1 = N3.frac (493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f5107f574aa50e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F02AtanH2 = N3.frac (1224422746279555152735462863925965928532781571169731803887824509701884005893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62166b29cd3db2dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3137241596212780225 : Int) * (1224422746279555152735462863925965928532781571169731803887824509701884005893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-768261994195461523397261787864157865827423401654291234782069323241192647357902057385162773185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH2) = N3.frac (-768261994195461523397261787864157865827423401654291234782069323241192647357902057385162773185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-768261994195461523397261787864157865827423401654291234782069323241192647357902057385162773185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH2)) = N3.frac (493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH2)) = q11EdgeS000G004082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F02AtanDown ^ 2) 1 4 q11EdgeS000G004082F02AtanH2 q11EdgeS000G004082F02AtanH1 q11EdgeS000G004082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_437b2ecbc1c047b6 : q11EdgeS000G004082F02AtanH0 = N3.frac (1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanH0_exact : hsum (-q11EdgeS000G004082F02AtanDown ^ 2) 0 6 = q11EdgeS000G004082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge8 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (-3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F02AtanH0 = N3.frac (1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_437b2ecbc1c047b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F02AtanH1 = N3.frac (493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f5107f574aa50e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3137241596212780225 : Int) * (493412237035736033571726616863378674315358917240985135566531829337609515462680609153246856919575871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1547953394108911189811490438228146169336159325418963914683315876823423844231044946360474537103118774875020276735950975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH1) = N3.frac (-1547953394108911189811490438228146169336159325418963914683315876823423844231044946360474537103118774875020276735950975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1547953394108911189811490438228146169336159325418963914683315876823423844231044946360474537103118774875020276735950975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH1)) = N3.frac (1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F02AtanDown ^ 2)) * q11EdgeS000G004082F02AtanH1)) = q11EdgeS000G004082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F02AtanDown ^ 2) 0 5 q11EdgeS000G004082F02AtanH1 q11EdgeS000G004082F02AtanH0 q11EdgeS000G004082F02AtanH1_exact hBridge33
theorem q11EdgeS000G004082F02AtanP0_exact : (q11EdgeS000G004082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c253218deead92cc : q11EdgeS000G004082F02AtanP1 = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanP1_exact : (q11EdgeS000G004082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G004082F02AtanP1 = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c253218deead92cc
  have hBridge2 : q11EdgeS000G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge10 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3137241596212780225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F02AtanP0 * (q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3137241596212780225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3137241596212780225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F02AtanP0 * (q11EdgeS000G004082F02AtanDown ^ 2)) = q11EdgeS000G004082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02AtanDown ^ 2) 0 q11EdgeS000G004082F02AtanP0 q11EdgeS000G004082F02AtanP1 q11EdgeS000G004082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_28173420d6b9d1bc : q11EdgeS000G004082F02AtanP2 = N3.frac (9842284833007713161397753624151050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanP2_exact : (q11EdgeS000G004082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G004082F02AtanP2 = N3.frac (9842284833007713161397753624151050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28173420d6b9d1bc
  have hBridge2 : q11EdgeS000G004082F02AtanP1 = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c253218deead92cc
  have hBridge3 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge10 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3137241596212780225 : Int) * (3137241596212780225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9842284833007713161397753624151050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F02AtanP1 * (q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (9842284833007713161397753624151050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9842284833007713161397753624151050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9842284833007713161397753624151050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F02AtanP1 * (q11EdgeS000G004082F02AtanDown ^ 2)) = q11EdgeS000G004082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02AtanDown ^ 2) 1 q11EdgeS000G004082F02AtanP1 q11EdgeS000G004082F02AtanP2 q11EdgeS000G004082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dcb9dda48a3bbf13 : q11EdgeS000G004082F02AtanP3 = N3.frac (30877625379885955100055162803864101538493223485973890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanP3_exact : (q11EdgeS000G004082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G004082F02AtanP3 = N3.frac (30877625379885955100055162803864101538493223485973890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcb9dda48a3bbf13
  have hBridge2 : q11EdgeS000G004082F02AtanP2 = N3.frac (9842284833007713161397753624151050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28173420d6b9d1bc
  have hBridge3 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge10 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9842284833007713161397753624151050625 : Int) * (3137241596212780225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (30877625379885955100055162803864101538493223485973890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F02AtanP2 * (q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (30877625379885955100055162803864101538493223485973890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30877625379885955100055162803864101538493223485973890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (30877625379885955100055162803864101538493223485973890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F02AtanP2 * (q11EdgeS000G004082F02AtanDown ^ 2)) = q11EdgeS000G004082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02AtanDown ^ 2) 2 q11EdgeS000G004082F02AtanP2 q11EdgeS000G004082F02AtanP3 q11EdgeS000G004082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4c7662923c14aa3 : q11EdgeS000G004082F02AtanP4 = N3.frac (96870570734053668151879242643364083931546370279104846493025246291312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanP4_exact : (q11EdgeS000G004082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G004082F02AtanP4 = N3.frac (96870570734053668151879242643364083931546370279104846493025246291312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4c7662923c14aa3
  have hBridge2 : q11EdgeS000G004082F02AtanP3 = N3.frac (30877625379885955100055162803864101538493223485973890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcb9dda48a3bbf13
  have hBridge3 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge10 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30877625379885955100055162803864101538493223485973890625 : Int) * (3137241596212780225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (96870570734053668151879242643364083931546370279104846493025246291312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F02AtanP3 * (q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (96870570734053668151879242643364083931546370279104846493025246291312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96870570734053668151879242643364083931546370279104846493025246291312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (96870570734053668151879242643364083931546370279104846493025246291312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F02AtanP3 * (q11EdgeS000G004082F02AtanDown ^ 2)) = q11EdgeS000G004082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02AtanDown ^ 2) 3 q11EdgeS000G004082F02AtanP3 q11EdgeS000G004082F02AtanP4 q11EdgeS000G004082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c2bb3a1268976fc8 : q11EdgeS000G004082F02AtanP5 = N3.frac (303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanP5_exact : (q11EdgeS000G004082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G004082F02AtanP5 = N3.frac (303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2bb3a1268976fc8
  have hBridge2 : q11EdgeS000G004082F02AtanP4 = N3.frac (96870570734053668151879242643364083931546370279104846493025246291312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4c7662923c14aa3
  have hBridge3 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge10 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96870570734053668151879242643364083931546370279104846493025246291312890625 : Int) * (3137241596212780225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F02AtanP4 * (q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F02AtanP4 * (q11EdgeS000G004082F02AtanDown ^ 2)) = q11EdgeS000G004082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02AtanDown ^ 2) 4 q11EdgeS000G004082F02AtanP4 q11EdgeS000G004082F02AtanP5 q11EdgeS000G004082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ddb4d794a7d521e : q11EdgeS000G004082F02AtanP6 = N3.frac (953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanP6_exact : (q11EdgeS000G004082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G004082F02AtanP6 = N3.frac (953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ddb4d794a7d521e
  have hBridge2 : q11EdgeS000G004082F02AtanP5 = N3.frac (303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2bb3a1268976fc8
  have hBridge3 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1771226015 : Int) * (1771226015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3137241596212780225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F02AtanDown ^ 2) = (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanDown) := pow_two q11EdgeS000G004082F02AtanDown
  have hBridge10 : (q11EdgeS000G004082F02AtanDown ^ 2) = N3.frac (3137241596212780225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303906383955745563259126360261170996904967093978299175329034768578627906756294409912587890625 : Int) * (3137241596212780225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F02AtanP5 * (q11EdgeS000G004082F02AtanDown ^ 2)) = N3.frac (953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F02AtanP5 * (q11EdgeS000G004082F02AtanDown ^ 2)) = q11EdgeS000G004082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F02AtanDown ^ 2) 5 q11EdgeS000G004082F02AtanP5 q11EdgeS000G004082F02AtanP6 q11EdgeS000G004082F02AtanP5_exact hBridge19
def q11EdgeS000G004082F02AtanSeries : QI := ⟨((3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Rat) / (693 * 2 ^ 520)), ((3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS000G004082F02AtanShifted : QI := ⟨((3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Rat) / (693 * 2 ^ 520)), ((3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS000G004082F02AtanPositive : QI := ⟨((355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889 : Rat) / (66089630126953125 * 2 ^ 520)), ((355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS000G004082F02AtanValue : QI := ⟨((862668800847 : Rat) / 549755813888), ((53916800053 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_a872b15549da7472 : q11EdgeS000G004082F02AtanSeries.lo = N3.frac (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fd61735a7b1782e : q11EdgeS000G004082F02AtanSeries.hi = N3.frac (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanSeries_exact : atser q11EdgeS000G004082F02AtanRatio = q11EdgeS000G004082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082F02AtanRatio q11EdgeS000G004082F02AtanDown q11EdgeS000G004082F02AtanUp q11EdgeS000G004082F02AtanH0 q11EdgeS000G004082F02AtanP6 q11EdgeS000G004082F02AtanSeries
    q11EdgeS000G004082F02AtanDown_exact q11EdgeS000G004082F02AtanUp_exact q11EdgeS000G004082F02AtanH0_exact q11EdgeS000G004082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F02AtanDown = N3.frac (1771226015) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082F02AtanUp = N3.frac (55350813) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G004082F02AtanH0 = N3.frac (1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_437b2ecbc1c047b6
  have hBridge7 : q11EdgeS000G004082F02AtanP6 = N3.frac (953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ddb4d794a7d521e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1771226015 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1771226015 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1771226015 : Int) * (1789497617560833543720362174707649000764316778271326475427732250766791978633826716833397869348598414066306023156837276958593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (3169604734004269217722145369064162929642512761375160181835857615012645650649558039857352727035808614781983163166582610070819999396895 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanH0) = N3.frac (3169604734004269217722145369064162929642512761375160181835857615012645650649558039857352727035808614781983163166582610070819999396895) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1771226015 : Int) * (953427749100577273006020475024455715398853049724874496049043506158931732773239633790928799182091119199462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1688736032629835317466020716985973724329884622834786300012080573975512609696990135199566160124030512426554645902099609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanP6) = N3.frac (1688736032629835317466020716985973724329884622834786300012080573975512609696990135199566160124030512426554645902099609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688736032629835317466020716985973724329884622834786300012080573975512609696990135199566160124030512426554645902099609375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (129902771740756562882001593614305671102298817141137407693236967228885585361306933476889704624925424032811895838623046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanP6) / (13 : Rat)) = N3.frac (129902771740756562882001593614305671102298817141137407693236967228885585361306933476889704624925424032811895838623046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((3169604734004269217722145369064162929642512761375160181835857615012645650649558039857352727035808614781983163166582610070819999396895 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (129902771740756562882001593614305671102298817141137407693236967228885585361306933476889704624925424032811895838623046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanH0) - ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanP6) / (13 : Rat))) = N3.frac (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((3169604734004269217722145369064162929642512761375160181835857615012645650649558039857352727035808614781983163166582610070819999396895 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (129902771740756562882001593614305671102298817141137407693236967228885585361306933476889704624925424032811895838623046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (3831817000910519855337066399135337712080120276199567221120912363966707498526336097083408796612552744369247594053850100806854657108706467652014272074603207895 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanH0) + ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanP6) / (13 : Rat))) = N3.frac (3831817000910519855337066399135337712080120276199567221120912363966707498526336097083408796612552744369247594053850100806854657108706467652014272074603207895) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55350813 : Int) * 1099511627776 - (1771226015 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082F02AtanUp - q11EdgeS000G004082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((3831817000910519855337066399135337712080120276199567221120912363966707498526336097083408796612552744369247594053850100806854657108706467652014272074603207895 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanH0) + ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F02AtanUp - q11EdgeS000G004082F02AtanDown)) = N3.frac (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082F02AtanSeries.lo = N3.frac (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a872b15549da7472
  have hBridge52 : q11EdgeS000G004082F02AtanSeries.hi = N3.frac (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fd61735a7b1782e
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanH0) - ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanP6) / (13 : Rat))) = q11EdgeS000G004082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanH0) + ((q11EdgeS000G004082F02AtanDown * q11EdgeS000G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F02AtanUp - q11EdgeS000G004082F02AtanDown)) = q11EdgeS000G004082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_de809bdbe4ec7f79 : q11EdgeS000G004082F02AtanShifted.lo = N3.frac (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_051a5ec193ab183c : q11EdgeS000G004082F02AtanShifted.hi = N3.frac (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanShifted_exact : atanS q11EdgeS000G004082F02AtanReduced = q11EdgeS000G004082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082F02AtanReduced q11EdgeS000G004082F02AtanRatio q11EdgeS000G004082F02AtanIndex q11EdgeS000G004082F02AtanSeries q11EdgeS000G004082F02AtanShifted
    q11EdgeS000G004082F02AtanIndex_exact q11EdgeS000G004082F02AtanRatio_exact q11EdgeS000G004082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F02AtanSeries.lo = N3.frac (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a872b15549da7472
  have hBridge5 : q11EdgeS000G004082F02AtanSeries.hi = N3.frac (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fd61735a7b1782e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082F02AtanSeries.lo) = N3.frac (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082F02AtanSeries.hi) = N3.frac (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082F02AtanShifted.lo = N3.frac (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de809bdbe4ec7f79
  have hBridge17 : q11EdgeS000G004082F02AtanShifted.hi = N3.frac (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_051a5ec193ab183c
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082F02AtanSeries.lo) = q11EdgeS000G004082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082F02AtanSeries.hi) = q11EdgeS000G004082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d0065a598f5e6c04 : q11EdgeS000G004082F02AtanPositive.lo = N3.frac (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72b789d5e5890640 : q11EdgeS000G004082F02AtanPositive.hi = N3.frac (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F02AtanPositive_exact : atanP q11EdgeS000G004082F02AtanMagnitude = q11EdgeS000G004082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082F02AtanMagnitude q11EdgeS000G004082F02AtanReduced q11EdgeS000G004082F02AtanShifted q11EdgeS000G004082F02AtanPositive
    q11EdgeS000G004082F02AtanReduced_exact q11EdgeS000G004082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F02AtanMagnitude = N3.frac (245321399616679954141) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (1 : Int) * 395193315000000000 < (245321399616679954141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244926206301679954140 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082F02AtanShifted.lo = N3.frac (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de809bdbe4ec7f79
  have hBridge24 : q11EdgeS000G004082F02AtanShifted.hi = N3.frac (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_051a5ec193ab183c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (3831817003073891600706049015482784592326784526083345733987737371512103271546718712085506371355924873792247530067610164073989446775251914797761053791862299863 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F02AtanShifted.hi) = N3.frac (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (3831817000910519855337066399135337532034878643510971066666703614539047350740175539466961733786116165133826283282440301837724046962068758174726639743060239145 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F02AtanShifted.lo) = N3.frac (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082F02AtanPositive.lo = N3.frac (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0065a598f5e6c04
  have hBridge46 : q11EdgeS000G004082F02AtanPositive.hi = N3.frac (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72b789d5e5890640
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F02AtanShifted.hi) = q11EdgeS000G004082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F02AtanShifted.lo) = q11EdgeS000G004082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082F02AtanValue_exact : atanI q11EdgeS000G004082F02AtanArgument = q11EdgeS000G004082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082F02AtanArgument q11EdgeS000G004082F02AtanMagnitude q11EdgeS000G004082F02AtanPositive q11EdgeS000G004082F02AtanValue
    q11EdgeS000G004082F02AtanMagnitude_exact q11EdgeS000G004082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F02AtanArgument = N3.frac (245321399616679954141) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (0 : Int) * 395193315000000000 ≤ (245321399616679954141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245321399616679954141 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F02AtanPositive.lo = N3.frac (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0065a598f5e6c04
  have hBridge10 : q11EdgeS000G004082F02AtanPositive.hi = N3.frac (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72b789d5e5890640
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1725337601694 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218945313337994420085485889534235542189551116686677766215543997716821683587172311959809852538471549626318205219900424500613161245786362855621178448595659692316365288441380864 rfl
  have hInt13 : (355963384507138380394550414941229452757074104351365633379023903304734413936340978306361943740867373654187188229958245794704431070560527276661415070117085364724516401922588889 : Int) * 1099511627776 < ((1725337601694 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7900655789208211506428156455917079059062177104106623695648094092240388503671634693600764859713608464238241990139488420325594632843494882974488513348097107683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS000G004082F02AtanPositive.lo) = N3.frac (1725337601694) 1099511627776 := root129_rdn_cert (1725337601694 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1725337601696 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218945314585093323932859945728428745543913028090655446772821105124853237601496048856975646441745741450660930958244010794737231659225329842172198322388820100452188709084725247 rfl
  have hInt17 : (355963384507344695602724380830447185033179799028430613734881783936607671815844462185037165966324207285603581111755191355039059295820205520601038736714290636075690232337776423 : Int) * 1099511627776 ≤ (1725337601696 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7900654542109307659054100261723875704700265700128943138370986684208834489347897796434970956439416639895516251795902126201524219404527896423468639554936699547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS000G004082F02AtanPositive.hi) = N3.frac (1725337601696) 1099511627776 := root129_rup_cert (1725337601696 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082F02AtanValue.lo = N3.frac (862668800847) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G004082F02AtanValue.hi = N3.frac (53916800053) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725337601694 : Int) * 549755813888 = (862668800847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082F02AtanPositive.lo) = q11EdgeS000G004082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725337601696 : Int) * 34359738368 = (53916800053 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082F02AtanPositive.hi) = q11EdgeS000G004082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082F02 : EV := ⟨⟨((3199345957597 : Rat) / 1099511627776), ((399918244713 : Rat) / 137438953472)⟩, ⟨((437203087173 : Rat) / 274877906944), ((3497624697427 : Rat) / 2199023255552)⟩, ⟨((862668800847 : Rat) / 549755813888), ((53916800053 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS000G004082F02AtU_exact : edge q11EdgeS000G004082F02U q11EdgeS000G004082Y = q11EdgeS000G004082F02 := by
  refine q11Edge082_exact q11EdgeS000G004082F02U q11EdgeS000G004082Y q11EdgeS000G004082F02LogArgument q11EdgeS000G004082F02AtanArgument q11EdgeS000G004082F02LogValue q11EdgeS000G004082F02AtanValue q11EdgeS000G004082F02
    q11EdgeS000G004082F02LogArgument_exact q11EdgeS000G004082F02AtanArgument_exact q11EdgeS000G004082F02LogValue_exact q11EdgeS000G004082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F02U = N3.frac (245321399616679954141) (50000595632258045000) := rfl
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
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (245321399616679954141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245321399616679954141 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082F02LogValue.lo = N3.frac (437203087173) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G004082F02LogValue.hi = N3.frac (3497624697427) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (437203087173 : Int) * (274877906944 : Int) = (437203087173 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.lo) = N3.frac (437203087173) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497624697427 : Int) * (2199023255552 : Int) = (3497624697427 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.hi) = N3.frac (3497624697427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082F02AtanValue.lo = N3.frac (862668800847) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G004082F02AtanValue.hi = N3.frac (53916800053) (34359738368) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((437203087173 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162325180229 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.lo) - (1 : Rat)) = N3.frac (162325180229) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13744059073348399738105364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (245321399616679954141 : Int) * (162325180229 : Int) * (13744059073348399738105364480000 : Int) = (39821840406808105070549279878289 : Int) * 50000595632258045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.lo) - (1 : Rat))) = N3.frac (39821840406808105070549279878289) (13744059073348399738105364480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (862668800847 : Int) * (85900369208427498363158528 : Int) = (1065377947355627305640625 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082F02AtanValue.lo) = N3.frac (1065377947355627305640625) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13744059073348399738105364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13744059073348399738105364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((39821840406808105070549279878289 : Int) * 85900369208427498363158528 + (1065377947355627305640625 : Int) * 13744059073348399738105364480000) * (13744059073348399738105364480000 : Int) = (39992300878385005439451779878289 : Int) * 13744059073348399738105364480000 * 85900369208427498363158528 := rfl
  have hBridge57 : ((q11EdgeS000G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F02AtanValue.lo)) = N3.frac (39992300878385005439451779878289) (13744059073348399738105364480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497624697427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298601441875 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298601441875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (175923956138859516647748665344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (245321399616679954141 : Int) * (1298601441875 : Int) * (175923956138859516647748665344 : Int) = (509719557224021857196658363287 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.hi) - (1 : Rat))) = N3.frac (509719557224021857196658363287) (175923956138859516647748665344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5368773075526718647697408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (53916800053 : Int) * (5368773075526718647697408 : Int) = (66586121709803892796875 : Int) * 10000119126451609 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082F02AtanValue.hi) = N3.frac (66586121709803892796875) (5368773075526718647697408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (175923956138859516647748665344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5368773075526718647697408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (175923956138859516647748665344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((509719557224021857196658363287 : Int) * 5368773075526718647697408 + (66586121709803892796875 : Int) * 175923956138859516647748665344) * (175923956138859516647748665344 : Int) = (511901451260208711155826363287 : Int) * 175923956138859516647748665344 * 5368773075526718647697408 := rfl
  have hBridge77 : ((q11EdgeS000G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F02AtanValue.hi)) = N3.frac (511901451260208711155826363287) (175923956138859516647748665344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13744059073348399738105364480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3199345957597 : Int) * 13744059073348399738105364480000 ≤ (39992300878385005439451779878289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9079523445989370289671597195264 rfl
  have hInt80 : (39992300878385005439451779878289 : Int) * 1099511627776 < ((3199345957597 : Int)+1) * 13744059073348399738105364480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4664535627359029448433767284735 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F02AtanValue.lo))) = N3.frac (3199345957597) 1099511627776 := root129_rdn_cert (3199345957597 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (175923956138859516647748665344 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3199345957704 : Int)-1) * 175923956138859516647748665344 < (511901451260208711155826363287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28740196870529260263969914879 rfl
  have hInt84 : (511901451260208711155826363287 : Int) * 1099511627776 ≤ (3199345957704 : Int) * 175923956138859516647748665344 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147183759268330256383778750464 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F02AtanValue.hi))) = N3.frac (3199345957704) 1099511627776 := root129_rup_cert (3199345957704 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082F02.g.lo = N3.frac (3199345957597) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3199345957597 : Int) * 1099511627776 = (3199345957597 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F02AtanValue.lo))) = q11EdgeS000G004082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082F02.g.hi = N3.frac (399918244713) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3199345957704 : Int) * 137438953472 = (399918244713 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F02AtanValue.hi))) = q11EdgeS000G004082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082F02.l.lo = N3.frac (437203087173) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (437203087173 : Int) * 274877906944 = (437203087173 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.lo) = q11EdgeS000G004082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082F02.l.hi = N3.frac (3497624697427) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497624697427 : Int) * 2199023255552 = (3497624697427 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F02LogValue.hi) = q11EdgeS000G004082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082F02.a.lo = N3.frac (862668800847) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (862668800847 : Int) * 549755813888 = (862668800847 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G004082F02AtanValue.lo = q11EdgeS000G004082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082F02.a.hi = N3.frac (53916800053) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53916800053 : Int) * 34359738368 = (53916800053 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS000G004082F02AtanValue.hi = q11EdgeS000G004082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082F02_exact : edge (q11EdgeS000G004082X + frequencyEdge 2) q11EdgeS000G004082Y = q11EdgeS000G004082F02 := by
  rw [q11EdgeS000G004082F02U_exact]
  exact q11EdgeS000G004082F02AtU_exact

end Li2Lean.P0.Q11Data
end
