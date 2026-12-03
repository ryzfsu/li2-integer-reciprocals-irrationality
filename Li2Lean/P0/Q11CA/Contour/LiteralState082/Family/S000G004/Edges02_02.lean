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
def q11EdgeS000G004082P02U : Rat := ((95319612719905819141 : Rat) / 50000595632258045000)
def q11EdgeS000G004082P02LogArgument : Rat := ((9085984746829051921613975017074201977881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082P02AtanArgument : Rat := ((95319612719905819141 : Rat) / 395193315000000000)
theorem q11EdgeS000G004082P02U_exact : q11EdgeS000G004082X - pinnedEdge 2 = q11EdgeS000G004082P02U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (16 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (95319612719905819141 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 2) = N3.frac (95319612719905819141) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P02U = N3.frac (95319612719905819141) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95319612719905819141 : Int) * 50000595632258045000 = (95319612719905819141 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 2) = q11EdgeS000G004082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P02LogArgument_exact : q11EdgeS000G004082P02U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P02LogArgument := by
  have hBridge1 : q11EdgeS000G004082P02U = N3.frac (95319612719905819141) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95319612719905819141 : Int) * (95319612719905819141 : Int) * (2500059563580582286823785467222025000000 : Int) = (9085828569072831232388975017074201977881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082P02U * q11EdgeS000G004082P02U) = N3.frac (9085828569072831232388975017074201977881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02U ^ 2) = (q11EdgeS000G004082P02U * q11EdgeS000G004082P02U) := pow_two q11EdgeS000G004082P02U
  have hBridge8 : (q11EdgeS000G004082P02U ^ 2) = N3.frac (9085828569072831232388975017074201977881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9085828569072831232388975017074201977881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (9085984746829051921613975017074201977881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P02U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (9085984746829051921613975017074201977881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P02LogArgument = N3.frac (9085984746829051921613975017074201977881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9085984746829051921613975017074201977881 : Int) * 2500059563580582286823785467222025000000 = (9085984746829051921613975017074201977881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082P02U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P02AtanArgument_exact : q11EdgeS000G004082P02U / q11EdgeS000G004082Y = q11EdgeS000G004082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P02U = N3.frac (95319612719905819141) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95319612719905819141 : Int) * 10000119126451609 * (395193315000000000 : Int) = (95319612719905819141 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P02U / q11EdgeS000G004082Y) = N3.frac (95319612719905819141) (395193315000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P02AtanArgument = N3.frac (95319612719905819141) (395193315000000000) := rfl
  have hInt10 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95319612719905819141 : Int) * 395193315000000000 = (95319612719905819141 : Int) * 395193315000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P02U / q11EdgeS000G004082Y) = q11EdgeS000G004082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P02LogK : Int := 2
def q11EdgeS000G004082P02LogDown : Rat := ((499495393253 : Rat) / 549755813888)
def q11EdgeS000G004082P02LogUp : Rat := ((998990786507 : Rat) / 1099511627776)
def q11EdgeS000G004082P02LogY : Rat := ((-50260420635 : Rat) / 1049251207141)
theorem q11EdgeS000G004082P02LogK_exact : logRed q11EdgeS000G004082P02LogArgument = q11EdgeS000G004082P02LogK := by
  have hBridge1 : q11EdgeS000G004082P02LogArgument = N3.frac (9085984746829051921613975017074201977881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-205437983697411229805189259678256995479 : Int) * 9085984746829051921613975017074201977881 + (746624765859835138213350217574210688171 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P02LogArgument.num = (9085984746829051921613975017074201977881 : Int) ∧ q11EdgeS000G004082P02LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-205437983697411229805189259678256995479) (746624765859835138213350217574210688171) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9085984746829051921613975017074201977881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9085984746829051921613975017074201977881 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9085984746829051921613975017074201977881 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10000238254322329147295141868888100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9085984746829051921613975017074201977881 : Int) * 1 * (10000238254322329147295141868888100000000 : Int) = (9085984746829051921613975017074201977881 : Int) * 2500059563580582286823785467222025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P02LogArgument / pow2z (2 : Int)) = N3.frac (9085984746829051921613975017074201977881) (10000238254322329147295141868888100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10000238254322329147295141868888100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000238254322329147295141868888099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (9085984746829051921613975017074201977881 : Int) * 3 ≤ (4 : Int) * 10000238254322329147295141868888100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12742998776802160824338642424329794066357 rfl
  have hBridge42 : (q11EdgeS000G004082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10000238254322329147295141868888100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000238254322329147295141868888099999999 rfl
  have hInt45 : (2 : Int) * 10000238254322329147295141868888100000000 ≤ (9085984746829051921613975017074201977881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7257477731842497470251641313446405933643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9085984746829051921613975017074201977881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G004082P02LogDown_exact : rdn (q11EdgeS000G004082P02LogArgument / pow2z q11EdgeS000G004082P02LogK) = q11EdgeS000G004082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogArgument = N3.frac (9085984746829051921613975017074201977881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10000238254322329147295141868888100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9085984746829051921613975017074201977881 : Int) * 1 * (10000238254322329147295141868888100000000 : Int) = (9085984746829051921613975017074201977881 : Int) * 2500059563580582286823785467222025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P02LogArgument / pow2z q11EdgeS000G004082P02LogK) = N3.frac (9085984746829051921613975017074201977881) (10000238254322329147295141868888100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10000238254322329147295141868888100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998990786506 : Int) * 10000238254322329147295141868888100000000 ≤ (9085984746829051921613975017074201977881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1066083846420330019679458972158457222656 rfl
  have hInt18 : (9085984746829051921613975017074201977881 : Int) * 1099511627776 < ((998990786506 : Int)+1) * 10000238254322329147295141868888100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8934154407901999127615682896729642777343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P02LogArgument / pow2z q11EdgeS000G004082P02LogK)) = N3.frac (998990786506) 1099511627776 := root129_rdn_cert (998990786506 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P02LogDown = N3.frac (499495393253) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998990786506 : Int) * 549755813888 = (499495393253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P02LogArgument / pow2z q11EdgeS000G004082P02LogK)) = q11EdgeS000G004082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P02LogUp_exact : rup (q11EdgeS000G004082P02LogArgument / pow2z q11EdgeS000G004082P02LogK) = q11EdgeS000G004082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogArgument = N3.frac (9085984746829051921613975017074201977881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10000238254322329147295141868888100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9085984746829051921613975017074201977881 : Int) * 1 * (10000238254322329147295141868888100000000 : Int) = (9085984746829051921613975017074201977881 : Int) * 2500059563580582286823785467222025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P02LogArgument / pow2z q11EdgeS000G004082P02LogK) = N3.frac (9085984746829051921613975017074201977881) (10000238254322329147295141868888100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10000238254322329147295141868888100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998990786507 : Int)-1) * 10000238254322329147295141868888100000000 < (9085984746829051921613975017074201977881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066083846420330019679458972158457222655 rfl
  have hInt18 : (9085984746829051921613975017074201977881 : Int) * 1099511627776 ≤ (998990786507 : Int) * 10000238254322329147295141868888100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8934154407901999127615682896729642777344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P02LogArgument / pow2z q11EdgeS000G004082P02LogK)) = N3.frac (998990786507) 1099511627776 := root129_rup_cert (998990786507 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P02LogUp = N3.frac (998990786507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998990786507 : Int) * 1099511627776 = (998990786507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P02LogArgument / pow2z q11EdgeS000G004082P02LogK)) = q11EdgeS000G004082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P02LogY_exact : logCoordinate q11EdgeS000G004082P02LogDown = q11EdgeS000G004082P02LogY := by
  have hBridge1 : q11EdgeS000G004082P02LogDown = N3.frac (499495393253) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499495393253 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50260420635 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P02LogDown - (1 : Rat)) = N3.frac (-50260420635) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499495393253 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049251207141 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P02LogDown + (1 : Rat)) = N3.frac (1049251207141) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50260420635 : Int) * 549755813888 * (1049251207141 : Int) = (-50260420635 : Int) * 549755813888 * (1049251207141 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P02LogDown - (1 : Rat)) / (q11EdgeS000G004082P02LogDown + (1 : Rat))) = N3.frac (-50260420635) (1049251207141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P02LogDown = ((q11EdgeS000G004082P02LogDown - (1 : Rat)) / (q11EdgeS000G004082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P02LogDown = N3.frac (-50260420635) (1049251207141) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt23 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50260420635 : Int) * 1049251207141 = (-50260420635 : Int) * 1049251207141 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P02LogDown = q11EdgeS000G004082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P02LogH0 : Rat := ((124628680823524383329257350274796498477452328082207316753180211486535465186659751953433800957558277521119915272741310846652 : Rat) / 124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877)
def q11EdgeS000G004082P02LogH1 : Rat := ((113272638016865388898738766900103411212530217182346985335156674366934583393796619797004428708661837 : Rat) / 339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751)
def q11EdgeS000G004082P02LogH2 : Rat := ((102915328462304347960536190397674027448480929296409126197242307031348641632 : Rat) / 513733154794848006911158005799781112630414787493790117806882386359572483785)
def q11EdgeS000G004082P02LogH3 : Rat := ((13356307618257245447588860569633690332768808368071 : Rat) / 93327285734195163284363824633950615420613338646397)
def q11EdgeS000G004082P02LogH4 : Rat := ((12132944041496966787561716 : Rat) / 108991881472997723249994219)
def q11EdgeS000G004082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P02LogP1 : Rat := ((2526109882407133803225 : Rat) / 1100928095686845689393881)
def q11EdgeS000G004082P02LogP2 : Rat := ((6381231137994983371411589872628453020400625 : Rat) / 1212042671872664458238491229012345654813160242161)
def q11EdgeS000G004082P02LogP3 : Rat := ((16119691039613248063418185847551289810893881817020194969417015625 : Rat) / 1334371830635968849119890924155275617221856590892961344952941263271616841)
def q11EdgeS000G004082P02LogP4 : Rat := ((40720110836516750510887737785166670690888372785278247446858116463790668382435500390625 : Rat) / 1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921)
def q11EdgeS000G004082P02LogP5 : Rat := ((102863474396838783516696663858650506304784330480683766561151477023990493613118355583178396718541129384765625 : Rat) / 1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401)
def q11EdgeS000G004082P02LogP6 : Rat := ((259844439212587638146508541420104448206260785553947758309091977687758017366259617105210768780260453051974535446412683281494140625 : Rat) / 1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281)
theorem q11EdgeS000G004082P02LogH6_exact : hsum (q11EdgeS000G004082P02LogY ^ 2) 6 0 = q11EdgeS000G004082P02LogH6 := by
  have hBridge1 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt2 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge6 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge8 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P02LogH5_exact : hsum (q11EdgeS000G004082P02LogY ^ 2) 5 1 = q11EdgeS000G004082P02LogH5 := by
  have hBridge1 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt2 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge6 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge8 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526109882407133803225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100928095686845689393881 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH6)) = q11EdgeS000G004082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 5 0 q11EdgeS000G004082P02LogH6 q11EdgeS000G004082P02LogH5 q11EdgeS000G004082P02LogH6_exact hBridge32
theorem q11EdgeS000G004082P02LogH4_exact : hsum (q11EdgeS000G004082P02LogY ^ 2) 4 2 = q11EdgeS000G004082P02LogH4 := by
  have hBridge1 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt2 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge6 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge8 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogH4 = N3.frac (12132944041496966787561716) (108991881472997723249994219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12110209052555302583332691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526109882407133803225 : Int) * (1 : Int) * (12110209052555302583332691 : Int) = (2526109882407133803225 : Int) * 1100928095686845689393881 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH5) = N3.frac (2526109882407133803225) (12110209052555302583332691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12110209052555302583332691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108991881472997723249994219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12110209052555302583332691 + (2526109882407133803225 : Int) * 9) * (108991881472997723249994219 : Int) = (12132944041496966787561716 : Int) * 9 * 12110209052555302583332691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH5)) = N3.frac (12132944041496966787561716) (108991881472997723249994219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108991881472997723249994219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108991881472997723249994219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12132944041496966787561716 : Int) * 108991881472997723249994219 = (12132944041496966787561716 : Int) * 108991881472997723249994219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH5)) = q11EdgeS000G004082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 4 1 q11EdgeS000G004082P02LogH5 q11EdgeS000G004082P02LogH4 q11EdgeS000G004082P02LogH5_exact hBridge32
theorem q11EdgeS000G004082P02LogH3_exact : hsum (q11EdgeS000G004082P02LogY ^ 2) 3 3 = q11EdgeS000G004082P02LogH3 := by
  have hBridge1 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt2 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge6 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge8 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogH3 = N3.frac (13356307618257245447588860569633690332768808368071) (93327285734195163284363824633950615420613338646397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P02LogH4 = N3.frac (12132944041496966787561716) (108991881472997723249994219) := rfl
  have hInt19 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108991881472997723249994219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13332469390599309040623403519135802202944762663771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526109882407133803225 : Int) * (12132944041496966787561716 : Int) * (13332469390599309040623403519135802202944762663771 : Int) = (3405461093990915280779578642555447117720814900 : Int) * 1100928095686845689393881 * 108991881472997723249994219 := rfl
  have hBridge23 : ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH4) = N3.frac (3405461093990915280779578642555447117720814900) (13332469390599309040623403519135802202944762663771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13332469390599309040623403519135802202944762663771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93327285734195163284363824633950615420613338646397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13332469390599309040623403519135802202944762663771 + (3405461093990915280779578642555447117720814900 : Int) * 7) * (93327285734195163284363824633950615420613338646397 : Int) = (13356307618257245447588860569633690332768808368071 : Int) * 7 * 13332469390599309040623403519135802202944762663771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH4)) = N3.frac (13356307618257245447588860569633690332768808368071) (93327285734195163284363824633950615420613338646397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93327285734195163284363824633950615420613338646397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93327285734195163284363824633950615420613338646397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13356307618257245447588860569633690332768808368071 : Int) * 93327285734195163284363824633950615420613338646397 = (13356307618257245447588860569633690332768808368071 : Int) * 93327285734195163284363824633950615420613338646397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH4)) = q11EdgeS000G004082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 3 2 q11EdgeS000G004082P02LogH4 q11EdgeS000G004082P02LogH3 q11EdgeS000G004082P02LogH4_exact hBridge32
theorem q11EdgeS000G004082P02LogH2_exact : hsum (q11EdgeS000G004082P02LogY ^ 2) 2 4 = q11EdgeS000G004082P02LogH2 := by
  have hBridge1 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt2 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge6 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge8 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogH2 = N3.frac (102915328462304347960536190397674027448480929296409126197242307031348641632) (513733154794848006911158005799781112630414787493790117806882386359572483785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P02LogH3 = N3.frac (13356307618257245447588860569633690332768808368071) (93327285734195163284363824633950615420613338646397) := rfl
  have hInt19 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93327285734195163284363824633950615420613338646397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102746630958969601382231601159956222526082957498758023561376477271914496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526109882407133803225 : Int) * (13356307618257245447588860569633690332768808368071 : Int) * (102746630958969601382231601159956222526082957498758023561376477271914496757 : Int) = (33739500666949315660917847543560984479594359530220527173165951886828975 : Int) * 1100928095686845689393881 * 93327285734195163284363824633950615420613338646397 := rfl
  have hBridge23 : ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH3) = N3.frac (33739500666949315660917847543560984479594359530220527173165951886828975) (102746630958969601382231601159956222526082957498758023561376477271914496757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102746630958969601382231601159956222526082957498758023561376477271914496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (513733154794848006911158005799781112630414787493790117806882386359572483785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102746630958969601382231601159956222526082957498758023561376477271914496757 + (33739500666949315660917847543560984479594359530220527173165951886828975 : Int) * 5) * (513733154794848006911158005799781112630414787493790117806882386359572483785 : Int) = (102915328462304347960536190397674027448480929296409126197242307031348641632 : Int) * 5 * 102746630958969601382231601159956222526082957498758023561376477271914496757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH3)) = N3.frac (102915328462304347960536190397674027448480929296409126197242307031348641632) (513733154794848006911158005799781112630414787493790117806882386359572483785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (513733154794848006911158005799781112630414787493790117806882386359572483785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (513733154794848006911158005799781112630414787493790117806882386359572483785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102915328462304347960536190397674027448480929296409126197242307031348641632 : Int) * 513733154794848006911158005799781112630414787493790117806882386359572483785 = (102915328462304347960536190397674027448480929296409126197242307031348641632 : Int) * 513733154794848006911158005799781112630414787493790117806882386359572483785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH3)) = q11EdgeS000G004082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 2 3 q11EdgeS000G004082P02LogH3 q11EdgeS000G004082P02LogH2 q11EdgeS000G004082P02LogH3_exact hBridge32
theorem q11EdgeS000G004082P02LogH1_exact : hsum (q11EdgeS000G004082P02LogY ^ 2) 1 5 = q11EdgeS000G004082P02LogH1 := by
  have hBridge1 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt2 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge6 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge8 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogH1 = N3.frac (113272638016865388898738766900103411212530217182346985335156674366934583393796619797004428708661837) (339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P02LogH2 = N3.frac (102915328462304347960536190397674027448480929296409126197242307031348641632) (513733154794848006911158005799781112630414787493790117806882386359572483785) := rfl
  have hInt19 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (513733154794848006911158005799781112630414787493790117806882386359572483785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113116652759897506986561755854014516367354694378323122044579573420639793316167169033488884470143917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526109882407133803225 : Int) * (102915328462304347960536190397674027448480929296409126197242307031348641632 : Int) * (113116652759897506986561755854014516367354694378323122044579573420639793316167169033488884470143917 : Int) = (51995085655960637392337015362964948391840934674621096859033648764930025876483587838514746172640 : Int) * 1100928095686845689393881 * 513733154794848006911158005799781112630414787493790117806882386359572483785 := rfl
  have hBridge23 : ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH2) = N3.frac (51995085655960637392337015362964948391840934674621096859033648764930025876483587838514746172640) (113116652759897506986561755854014516367354694378323122044579573420639793316167169033488884470143917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113116652759897506986561755854014516367354694378323122044579573420639793316167169033488884470143917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113116652759897506986561755854014516367354694378323122044579573420639793316167169033488884470143917 + (51995085655960637392337015362964948391840934674621096859033648764930025876483587838514746172640 : Int) * 3) * (339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751 : Int) = (113272638016865388898738766900103411212530217182346985335156674366934583393796619797004428708661837 : Int) * 3 * 113116652759897506986561755854014516367354694378323122044579573420639793316167169033488884470143917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH2)) = N3.frac (113272638016865388898738766900103411212530217182346985335156674366934583393796619797004428708661837) (339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113272638016865388898738766900103411212530217182346985335156674366934583393796619797004428708661837 : Int) * 339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751 = (113272638016865388898738766900103411212530217182346985335156674366934583393796619797004428708661837 : Int) * 339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH2)) = q11EdgeS000G004082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 1 4 q11EdgeS000G004082P02LogH2 q11EdgeS000G004082P02LogH1 q11EdgeS000G004082P02LogH2_exact hBridge32
theorem q11EdgeS000G004082P02LogH0_exact : hsum (q11EdgeS000G004082P02LogY ^ 2) 0 6 = q11EdgeS000G004082P02LogH0 := by
  have hBridge1 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt2 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge6 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge8 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P02LogH0 = N3.frac (124628680823524383329257350274796498477452328082207316753180211486535465186659751953433800957558277521119915272741310846652) (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P02LogH1 = N3.frac (113272638016865388898738766900103411212530217182346985335156674366934583393796619797004428708661837) (339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751) := rfl
  have hInt19 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526109882407133803225 : Int) * (113272638016865388898738766900103411212530217182346985335156674366934583393796619797004428708661837 : Int) * (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 : Int) = (95379710100243220492670741292685980819889343100228817234910842869228394431625228296435689016272968654766367732741674775 : Int) * 1100928095686845689393881 * 339349958279692520959685267562043549102064083134969366133738720261919379948501507100466653410431751 := rfl
  have hBridge23 : ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH1) = N3.frac (95379710100243220492670741292685980819889343100228817234910842869228394431625228296435689016272968654766367732741674775) (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 + (95379710100243220492670741292685980819889343100228817234910842869228394431625228296435689016272968654766367732741674775 : Int) * 1) * (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 : Int) = (124628680823524383329257350274796498477452328082207316753180211486535465186659751953433800957558277521119915272741310846652 : Int) * 1 * 124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH1)) = N3.frac (124628680823524383329257350274796498477452328082207316753180211486535465186659751953433800957558277521119915272741310846652) (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124628680823524383329257350274796498477452328082207316753180211486535465186659751953433800957558277521119915272741310846652 : Int) * 124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 = (124628680823524383329257350274796498477452328082207316753180211486535465186659751953433800957558277521119915272741310846652 : Int) * 124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P02LogY ^ 2) * q11EdgeS000G004082P02LogH1)) = q11EdgeS000G004082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 0 5 q11EdgeS000G004082P02LogH1 q11EdgeS000G004082P02LogH0 q11EdgeS000G004082P02LogH1_exact hBridge32
theorem q11EdgeS000G004082P02LogP0_exact : (q11EdgeS000G004082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P02LogP0 := by
  have hBridge1 : q11EdgeS000G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P02LogP1_exact : (q11EdgeS000G004082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P02LogP1 := by
  have hBridge1 : q11EdgeS000G004082P02LogP1 = N3.frac (2526109882407133803225) (1100928095686845689393881) := rfl
  have hBridge2 : q11EdgeS000G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt4 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge8 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge10 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2526109882407133803225 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1 * 1100928095686845689393881 := rfl
  have hBridge15 : (q11EdgeS000G004082P02LogP0 * (q11EdgeS000G004082P02LogY ^ 2)) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2526109882407133803225 : Int) * 1100928095686845689393881 = (2526109882407133803225 : Int) * 1100928095686845689393881 := rfl
  have hBridge19 : (q11EdgeS000G004082P02LogP0 * (q11EdgeS000G004082P02LogY ^ 2)) = q11EdgeS000G004082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 0 q11EdgeS000G004082P02LogP0 q11EdgeS000G004082P02LogP1 q11EdgeS000G004082P02LogP0_exact hBridge19
theorem q11EdgeS000G004082P02LogP2_exact : (q11EdgeS000G004082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P02LogP2 := by
  have hBridge1 : q11EdgeS000G004082P02LogP2 = N3.frac (6381231137994983371411589872628453020400625) (1212042671872664458238491229012345654813160242161) := rfl
  have hBridge2 : q11EdgeS000G004082P02LogP1 = N3.frac (2526109882407133803225) (1100928095686845689393881) := rfl
  have hBridge3 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt4 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge8 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge10 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge9.trans hBridge8
  have hInt11 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1212042671872664458238491229012345654813160242161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2526109882407133803225 : Int) * (2526109882407133803225 : Int) * (1212042671872664458238491229012345654813160242161 : Int) = (6381231137994983371411589872628453020400625 : Int) * 1100928095686845689393881 * 1100928095686845689393881 := rfl
  have hBridge15 : (q11EdgeS000G004082P02LogP1 * (q11EdgeS000G004082P02LogY ^ 2)) = N3.frac (6381231137994983371411589872628453020400625) (1212042671872664458238491229012345654813160242161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1212042671872664458238491229012345654813160242161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1212042671872664458238491229012345654813160242161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6381231137994983371411589872628453020400625 : Int) * 1212042671872664458238491229012345654813160242161 = (6381231137994983371411589872628453020400625 : Int) * 1212042671872664458238491229012345654813160242161 := rfl
  have hBridge19 : (q11EdgeS000G004082P02LogP1 * (q11EdgeS000G004082P02LogY ^ 2)) = q11EdgeS000G004082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 1 q11EdgeS000G004082P02LogP1 q11EdgeS000G004082P02LogP2 q11EdgeS000G004082P02LogP1_exact hBridge19
theorem q11EdgeS000G004082P02LogP3_exact : (q11EdgeS000G004082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P02LogP3 := by
  have hBridge1 : q11EdgeS000G004082P02LogP3 = N3.frac (16119691039613248063418185847551289810893881817020194969417015625) (1334371830635968849119890924155275617221856590892961344952941263271616841) := rfl
  have hBridge2 : q11EdgeS000G004082P02LogP2 = N3.frac (6381231137994983371411589872628453020400625) (1212042671872664458238491229012345654813160242161) := rfl
  have hBridge3 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt4 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge8 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge10 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge9.trans hBridge8
  have hInt11 : (1212042671872664458238491229012345654813160242161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1334371830635968849119890924155275617221856590892961344952941263271616841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6381231137994983371411589872628453020400625 : Int) * (2526109882407133803225 : Int) * (1334371830635968849119890924155275617221856590892961344952941263271616841 : Int) = (16119691039613248063418185847551289810893881817020194969417015625 : Int) * 1212042671872664458238491229012345654813160242161 * 1100928095686845689393881 := rfl
  have hBridge15 : (q11EdgeS000G004082P02LogP2 * (q11EdgeS000G004082P02LogY ^ 2)) = N3.frac (16119691039613248063418185847551289810893881817020194969417015625) (1334371830635968849119890924155275617221856590892961344952941263271616841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1334371830635968849119890924155275617221856590892961344952941263271616841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1334371830635968849119890924155275617221856590892961344952941263271616841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16119691039613248063418185847551289810893881817020194969417015625 : Int) * 1334371830635968849119890924155275617221856590892961344952941263271616841 = (16119691039613248063418185847551289810893881817020194969417015625 : Int) * 1334371830635968849119890924155275617221856590892961344952941263271616841 := rfl
  have hBridge19 : (q11EdgeS000G004082P02LogP2 * (q11EdgeS000G004082P02LogY ^ 2)) = q11EdgeS000G004082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 2 q11EdgeS000G004082P02LogP2 q11EdgeS000G004082P02LogP3 q11EdgeS000G004082P02LogP2_exact hBridge19
theorem q11EdgeS000G004082P02LogP4_exact : (q11EdgeS000G004082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P02LogP4 := by
  have hBridge1 : q11EdgeS000G004082P02LogP4 = N3.frac (40720110836516750510887737785166670690888372785278247446858116463790668382435500390625) (1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921) := rfl
  have hBridge2 : q11EdgeS000G004082P02LogP3 = N3.frac (16119691039613248063418185847551289810893881817020194969417015625) (1334371830635968849119890924155275617221856590892961344952941263271616841) := rfl
  have hBridge3 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt4 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge8 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge10 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge9.trans hBridge8
  have hInt11 : (1334371830635968849119890924155275617221856590892961344952941263271616841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16119691039613248063418185847551289810893881817020194969417015625 : Int) * (2526109882407133803225 : Int) * (1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921 : Int) = (40720110836516750510887737785166670690888372785278247446858116463790668382435500390625 : Int) * 1334371830635968849119890924155275617221856590892961344952941263271616841 * 1100928095686845689393881 := rfl
  have hBridge15 : (q11EdgeS000G004082P02LogP3 * (q11EdgeS000G004082P02LogY ^ 2)) = N3.frac (40720110836516750510887737785166670690888372785278247446858116463790668382435500390625) (1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40720110836516750510887737785166670690888372785278247446858116463790668382435500390625 : Int) * 1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921 = (40720110836516750510887737785166670690888372785278247446858116463790668382435500390625 : Int) * 1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921 := rfl
  have hBridge19 : (q11EdgeS000G004082P02LogP3 * (q11EdgeS000G004082P02LogY ^ 2)) = q11EdgeS000G004082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 3 q11EdgeS000G004082P02LogP3 q11EdgeS000G004082P02LogP4 q11EdgeS000G004082P02LogP3_exact hBridge19
theorem q11EdgeS000G004082P02LogP5_exact : (q11EdgeS000G004082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P02LogP5 := by
  have hBridge1 : q11EdgeS000G004082P02LogP5 = N3.frac (102863474396838783516696663858650506304784330480683766561151477023990493613118355583178396718541129384765625) (1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401) := rfl
  have hBridge2 : q11EdgeS000G004082P02LogP4 = N3.frac (40720110836516750510887737785166670690888372785278247446858116463790668382435500390625) (1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921) := rfl
  have hBridge3 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt4 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge8 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge10 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge9.trans hBridge8
  have hInt11 : (1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40720110836516750510887737785166670690888372785278247446858116463790668382435500390625 : Int) * (2526109882407133803225 : Int) * (1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401 : Int) = (102863474396838783516696663858650506304784330480683766561151477023990493613118355583178396718541129384765625 : Int) * 1469047438440227363461840985117071641134476550367832753825708745722594718391781416019336161949921 * 1100928095686845689393881 := rfl
  have hBridge15 : (q11EdgeS000G004082P02LogP4 * (q11EdgeS000G004082P02LogY ^ 2)) = N3.frac (102863474396838783516696663858650506304784330480683766561151477023990493613118355583178396718541129384765625) (1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102863474396838783516696663858650506304784330480683766561151477023990493613118355583178396718541129384765625 : Int) * 1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401 = (102863474396838783516696663858650506304784330480683766561151477023990493613118355583178396718541129384765625 : Int) * 1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401 := rfl
  have hBridge19 : (q11EdgeS000G004082P02LogP4 * (q11EdgeS000G004082P02LogY ^ 2)) = q11EdgeS000G004082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 4 q11EdgeS000G004082P02LogP4 q11EdgeS000G004082P02LogP5 q11EdgeS000G004082P02LogP4_exact hBridge19
theorem q11EdgeS000G004082P02LogP6_exact : (q11EdgeS000G004082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P02LogP6 := by
  have hBridge1 : q11EdgeS000G004082P02LogP6 = N3.frac (259844439212587638146508541420104448206260785553947758309091977687758017366259617105210768780260453051974535446412683281494140625) (1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281) := rfl
  have hBridge2 : q11EdgeS000G004082P02LogP5 = N3.frac (102863474396838783516696663858650506304784330480683766561151477023990493613118355583178396718541129384765625) (1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401) := rfl
  have hBridge3 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hInt4 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge8 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge10 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge9.trans hBridge8
  have hInt11 : (1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102863474396838783516696663858650506304784330480683766561151477023990493613118355583178396718541129384765625 : Int) * (2526109882407133803225 : Int) * (1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281 : Int) = (259844439212587638146508541420104448206260785553947758309091977687758017366259617105210768780260453051974535446412683281494140625 : Int) * 1617315598875638183230710123811737824631590113494897245921367540826834244054910736690095652838207851330716219545565833401 * 1100928095686845689393881 := rfl
  have hBridge15 : (q11EdgeS000G004082P02LogP5 * (q11EdgeS000G004082P02LogY ^ 2)) = N3.frac (259844439212587638146508541420104448206260785553947758309091977687758017366259617105210768780260453051974535446412683281494140625) (1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (259844439212587638146508541420104448206260785553947758309091977687758017366259617105210768780260453051974535446412683281494140625 : Int) * 1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281 = (259844439212587638146508541420104448206260785553947758309091977687758017366259617105210768780260453051974535446412683281494140625 : Int) * 1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281 := rfl
  have hBridge19 : (q11EdgeS000G004082P02LogP5 * (q11EdgeS000G004082P02LogY ^ 2)) = q11EdgeS000G004082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02LogY ^ 2) 5 q11EdgeS000G004082P02LogP5 q11EdgeS000G004082P02LogP6 q11EdgeS000G004082P02LogP5_exact hBridge19
def q11EdgeS000G004082P02LogPositive : QI := ⟨((1418830180145 : Rat) / 1099511627776), ((1418830180147 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082P02LogPositive_exact : logPos q11EdgeS000G004082P02LogArgument q11EdgeS000G004082P02LogK = q11EdgeS000G004082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P02LogArgument q11EdgeS000G004082P02LogK q11EdgeS000G004082P02LogDown q11EdgeS000G004082P02LogUp q11EdgeS000G004082P02LogY q11EdgeS000G004082P02LogH0 q11EdgeS000G004082P02LogP6 q11EdgeS000G004082P02LogPositive
    q11EdgeS000G004082P02LogDown_exact q11EdgeS000G004082P02LogUp_exact q11EdgeS000G004082P02LogY_exact q11EdgeS000G004082P02LogH0_exact q11EdgeS000G004082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P02LogDown = N3.frac (499495393253) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G004082P02LogUp = N3.frac (998990786507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082P02LogY = N3.frac (-50260420635) (1049251207141) := rfl
  have hBridge7 : q11EdgeS000G004082P02LogH0 = N3.frac (124628680823524383329257350274796498477452328082207316753180211486535465186659751953433800957558277521119915272741310846652) (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877) := rfl
  have hBridge8 : q11EdgeS000G004082P02LogP6 = N3.frac (259844439212587638146508541420104448206260785553947758309091977687758017366259617105210768780260453051974535446412683281494140625) (1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499495393253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499495393252 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049251207141 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049251207140 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50260420635 : Int) * 1 < (0 : Int) * 1049251207141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50260420634 rfl
  have hBridge16 : q11EdgeS000G004082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082P02LogY) = N3.frac (50260420635) (1049251207141) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50260420635) (1049251207141))
  have hInt18 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50260420635 : Int) * (124628680823524383329257350274796498477452328082207316753180211486535465186659751953433800957558277521119915272741310846652 : Int) * (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 : Int) = (-6263889921375493709307456126976804852501891072571762599289519903271531119126917923804345768753744810737552037883539032694017501464020 : Int) * 1049251207141 * 124533301113424140108764679533503812496632438739107087935945300643666236792228126725137365268542004552465148905008569171877 := rfl
  have hBridge22 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0) = N3.frac (-6263889921375493709307456126976804852501891072571762599289519903271531119126917923804345768753744810737552037883539032694017501464020) (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6263889921375493709307456126976804852501891072571762599289519903271531119126917923804345768753744810737552037883539032694017501464020 : Int) * (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 : Int) = (-12527779842750987418614912253953609705003782145143525198579039806543062238253835847608691537507489621475104075767078065388035002928040 : Int) * 1 * 130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) = N3.frac (-12527779842750987418614912253953609705003782145143525198579039806543062238253835847608691537507489621475104075767078065388035002928040) (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1868242329750443425347610368931724735996219232535743253412407054421410912773723595386406084996880758872175591163859822041108741756104924393608275054511685621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50260420635 : Int) * (259844439212587638146508541420104448206260785553947758309091977687758017366259617105210768780260453051974535446412683281494140625 : Int) * (1868242329750443425347610368931724735996219232535743253412407054421410912773723595386406084996880758872175591163859822041108741756104924393608275054511685621 : Int) = (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875 : Int) * 1049251207141 * 1780548182394786734450661860781811246108944287194307805945663928869869099710334717134377230104948137007363865577923054030493568102996074314819281 := rfl
  have hBridge32 : ((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) = N3.frac (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875) (1868242329750443425347610368931724735996219232535743253412407054421410912773723595386406084996880758872175591163859822041108741756104924393608275054511685621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049251207141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50260420635 : Int) * (-50260420635 : Int) * (1100928095686845689393881 : Int) = (2526109882407133803225 : Int) * 1049251207141 * 1049251207141 := rfl
  have hBridge37 : (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) = N3.frac (2526109882407133803225) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082P02LogY ^ 2) = (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogY) := pow_two q11EdgeS000G004082P02LogY
  have hBridge39 : (q11EdgeS000G004082P02LogY ^ 2) = N3.frac (2526109882407133803225) (1100928095686845689393881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100928095686845689393881 - (2526109882407133803225 : Int) * 1) * (1100928095686845689393881 : Int) = (1098401985804438555590656 : Int) * 1 * 1100928095686845689393881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2)) = N3.frac (1098401985804438555590656) (1100928095686845689393881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1868242329750443425347610368931724735996219232535743253412407054421410912773723595386406084996880758872175591163859822041108741756104924393608275054511685621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100928095686845689393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1863955596193180906881021593136509376913932537709573781107388071858193896330044054086059517905669678663034122948204626259343160616223220690296524198585040896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098401985804438555590656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875 : Int) * 1100928095686845689393881 * (1863955596193180906881021593136509376913932537709573781107388071858193896330044054086059517905669678663034122948204626259343160616223220690296524198585040896 : Int) = (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875 : Int) * 1868242329750443425347610368931724735996219232535743253412407054421410912773723595386406084996880758872175591163859822041108741756104924393608275054511685621 * (1098401985804438555590656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))) = N3.frac (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875) (1863955596193180906881021593136509376913932537709573781107388071858193896330044054086059517905669678663034122948204626259343160616223220690296524198585040896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1863955596193180906881021593136509376913932537709573781107388071858193896330044054086059517905669678663034122948204626259343160616223220690296524198585040896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875 : Int) * (931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448 : Int) = (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875 : Int) * 1 * 1863955596193180906881021593136509376913932537709573781107388071858193896330044054086059517905669678663034122948204626259343160616223220690296524198585040896 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2)))) = N3.frac (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875) (931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G004082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G004082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G004082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998990786507 : Int) * 549755813888 - (499495393253 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G004082P02LogUp - q11EdgeS000G004082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998990786506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499495393253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998990786506 : Int) = (1 : Int) * 1099511627776 * (499495393253 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082P02LogUp - q11EdgeS000G004082P02LogDown) / q11EdgeS000G004082P02LogDown) = N3.frac (1) (998990786506) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12527779842750987418614912253953609705003782145143525198579039806543062238253835847608691537507489621475104075767078065388035002928040 : Int) * 931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448 - (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875 : Int) * 130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657) * (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) = (-6880269128499251787000085438254979932262742316963099691210104892401738144847213097321465849935188471225723023756002866948472156564692992570470905362150556495 : Int) * 130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 * 931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) = N3.frac (-6880269128499251787000085438254979932262742316963099691210104892401738144847213097321465849935188471225723023756002866948472156564692992570470905362150556495) (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6880269128499251787000085438254979932262742316963099691210104892401738144847213097321465849935188471225723023756002866948472156564692992570470905362150556495 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496) * (34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 : Int) = (44156737073969299460456751105100375690311290599614190664791174725342105629063963535178285073813790822927720349629614142863862750480680064569797426756448260429364180933747557 : Int) * 71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) + ((q11EdgeS000G004082P02LogK : Rat) * L2.lo)) = N3.frac (44156737073969299460456751105100375690311290599614190664791174725342105629063963535178285073813790822927720349629614142863862750480680064569797426756448260429364180933747557) (34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12527779842750987418614912253953609705003782145143525198579039806543062238253835847608691537507489621475104075767078065388035002928040 : Int) * 931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448 + (13059890814490342880044691048394769812481238322446945817430279143490752642921843212321934289227616255247909668845418963526927619100341796875 : Int) * 130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657) * (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) = (-6880269128499249775776900006742176405380320864168548569099403235572082260584224999745558839971333773647842482703099558770383154370172609423617563909513837745 : Int) * 130666716522513918369051255034832892015417307344386843981259844785312963250150109573403503617061945909737974955912555544541140958773657 * 931977798096590453440510796568254688456966268854786890553694035929096948165022027043029758952834839331517061474102313129671580308111610345148262099292520448 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) = N3.frac (-6880269128499249775776900006742176405380320864168548569099403235572082260584224999745558839971333773647842482703099558770383154370172609423617563909513837745) (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998990786506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6880269128499249775776900006742176405380320864168548569099403235572082260584224999745558839971333773647842482703099558770383154370172609423617563909513837745 : Int) * 998990786506 + (1 : Int) * 71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496) * (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) = (-6880269128427414988686992790473390639118258449828540010656328406250845080394662719005175532744634950038613840746178525763674486479025387440326819451104689329 : Int) * 71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 * 998990786506 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) + ((q11EdgeS000G004082P02LogUp - q11EdgeS000G004082P02LogDown) / q11EdgeS000G004082P02LogDown)) = N3.frac (-6880269128427414988686992790473390639118258449828540010656328406250845080394662719005175532744634950038613840746178525763674486479025387440326819451104689329) (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6880269128427414988686992790473390639118258449828540010656328406250845080394662719005175532744634950038613840746178525763674486479025387440326819451104689329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496) * (34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 : Int) = (44156737074003553915287215100408519412356389156993947068988938784196461558246883638179579804576256735437512565877440197647612949585313091337582265088860529620702163284712603 : Int) * 71762290453437464914919331335755611011186402701818590572634440766540465008706696082313291439368282628526813733505878110984711683724593996576416181645524074496 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) + ((q11EdgeS000G004082P02LogUp - q11EdgeS000G004082P02LogDown) / q11EdgeS000G004082P02LogDown)) + ((q11EdgeS000G004082P02LogK : Rat) * L2.hi)) = N3.frac (44156737074003553915287215100408519412356389156993947068988938784196461558246883638179579804576256735437512565877440197647612949585313091337582265088860529620702163284712603) (34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418830180145 : Int) * 34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 ≤ (44156737073969299460456751105100375690311290599614190664791174725342105629063963535178285073813790822927720349629614142863862750480680064569797426756448260429364180933747557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14667804029453007541713403134801743144684724222601158021155797558863658600600048747983222966264871635548219646686726949313631467933810909018036744204819247173760008933343232 rfl
  have hInt115 : (44156737073969299460456751105100375690311290599614190664791174725342105629063963535178285073813790822927720349629614142863862750480680064569797426756448260429364180933747557 : Int) * 1099511627776 < ((1418830180145 : Int)+1) * 34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19551122616511359807395927679443295370018264736624778187871702959239209006853629422370328631029116892000958349713094385041108524076588907769881433230828752826239991066656767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) + ((q11EdgeS000G004082P02LogK : Rat) * L2.lo))) = N3.frac (1418830180145) 1099511627776 := root129_rdn_cert (1418830180145 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418830180147 : Int)-1) * 34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 < (44156737074003553915287215100408519412356389156993947068988938784196461558246883638179579804576256735437512565877440197647612949585313091337582265088860529620702163284712603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18112048772711573787221602855318315136947036633219381582669850444750255101053523033800228436325724334180862166872238706258048480500298644833734046051091421258897060872060927 rfl
  have hInt119 : (44156737074003553915287215100408519412356389156993947068988938784196461558246883638179579804576256735437512565877440197647612949585313091337582265088860529620702163284712603 : Int) * 1099511627776 ≤ (1418830180147 : Int) * 34218926645964367349109330814245038514702988959225936209027500518102867607453678170353551597293988527549177996399821334354739992010399816787918177435648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16106877873252793561887727958926723377755952326006554626357650073352612506400155136553323160968264193368315829527582628096691511510101171954184131384556578741102939127939072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) + ((q11EdgeS000G004082P02LogUp - q11EdgeS000G004082P02LogDown) / q11EdgeS000G004082P02LogDown)) + ((q11EdgeS000G004082P02LogK : Rat) * L2.hi))) = N3.frac (1418830180147) 1099511627776 := root129_rup_cert (1418830180147 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082P02LogPositive.lo = N3.frac (1418830180145) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G004082P02LogPositive.hi = N3.frac (1418830180147) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418830180145 : Int) * 1099511627776 = (1418830180145 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) + ((q11EdgeS000G004082P02LogK : Rat) * L2.lo))) = q11EdgeS000G004082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418830180147 : Int) * 1099511627776 = (1418830180147 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082P02LogY * q11EdgeS000G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P02LogY) * q11EdgeS000G004082P02LogP6) / ((1 : Rat) - (q11EdgeS000G004082P02LogY ^ 2))))) + ((q11EdgeS000G004082P02LogUp - q11EdgeS000G004082P02LogDown) / q11EdgeS000G004082P02LogDown)) + ((q11EdgeS000G004082P02LogK : Rat) * L2.hi))) = q11EdgeS000G004082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082P02LogValue : QI := ⟨((1418830180145 : Rat) / 1099511627776), ((1418830180147 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082P02LogValue_exact : logI q11EdgeS000G004082P02LogArgument = q11EdgeS000G004082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P02LogArgument q11EdgeS000G004082P02LogK q11EdgeS000G004082P02LogPositive q11EdgeS000G004082P02LogValue q11EdgeS000G004082P02LogK_exact q11EdgeS000G004082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P02LogArgument = N3.frac (9085984746829051921613975017074201977881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (9085984746829051921613975017074201977881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9085984746829051921613975017074201977880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P02LogPositive.lo = N3.frac (1418830180145) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G004082P02LogPositive.hi = N3.frac (1418830180147) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082P02LogValue.lo = N3.frac (1418830180145) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G004082P02LogValue.hi = N3.frac (1418830180147) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418830180145 : Int) * 1099511627776 = (1418830180145 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G004082P02LogPositive.lo = q11EdgeS000G004082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418830180147 : Int) * 1099511627776 = (1418830180147 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082P02LogPositive.hi = q11EdgeS000G004082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P02AtanMagnitude : Rat := ((95319612719905819141 : Rat) / 395193315000000000)
def q11EdgeS000G004082P02AtanReduced : Rat := ((395193315000000000 : Rat) / 95319612719905819141)
def q11EdgeS000G004082P02AtanRatio : Rat := ((395193315000000000 : Rat) / 95319612719905819141)
def q11EdgeS000G004082P02AtanDown : Rat := ((4558554453 : Rat) / 1099511627776)
def q11EdgeS000G004082P02AtanUp : Rat := ((2279277227 : Rat) / 549755813888)
def q11EdgeS000G004082P02AtanIndex : Nat := 0
theorem q11EdgeS000G004082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P02AtanArgument = q11EdgeS000G004082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P02AtanArgument = N3.frac (95319612719905819141) (395193315000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (0 : Int) * 395193315000000000 ≤ (95319612719905819141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95319612719905819141 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P02AtanMagnitude = N3.frac (95319612719905819141) (395193315000000000) := rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95319612719905819141 : Int) * 395193315000000000 = (95319612719905819141 : Int) * 395193315000000000 := rfl
  have hBridge11 : q11EdgeS000G004082P02AtanArgument = q11EdgeS000G004082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P02AtanMagnitude = q11EdgeS000G004082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P02AtanMagnitude = N3.frac (95319612719905819141) (395193315000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (1 : Int) * 395193315000000000 < (95319612719905819141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94924419404905819140 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 395193315000000000 * (95319612719905819141 : Int) = (395193315000000000 : Int) * 1 * (95319612719905819141 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P02AtanMagnitude) = N3.frac (395193315000000000) (95319612719905819141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P02AtanReduced = N3.frac (395193315000000000) (95319612719905819141) := rfl
  have hInt14 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (395193315000000000 : Int) * 95319612719905819141 = (395193315000000000 : Int) * 95319612719905819141 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P02AtanMagnitude) = q11EdgeS000G004082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P02AtanIndex_exact : atIdx q11EdgeS000G004082P02AtanReduced = q11EdgeS000G004082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P02AtanReduced = N3.frac (395193315000000000) (95319612719905819141) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (95319612719905819141 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95319612719905819140 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (395193315000000000 : Int) * 8 < (1 : Int) * 95319612719905819141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92158066199905819140 rfl
  have hBridge13 : q11EdgeS000G004082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P02AtanIndex]
theorem q11EdgeS000G004082P02AtanRatio_exact : (q11EdgeS000G004082P02AtanReduced - (q11EdgeS000G004082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P02AtanReduced * ((q11EdgeS000G004082P02AtanIndex : Rat) / 4)) = q11EdgeS000G004082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P02AtanReduced = N3.frac (395193315000000000) (95319612719905819141) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((395193315000000000 : Int) * 1 - (0 : Int) * 95319612719905819141) * (95319612719905819141 : Int) = (395193315000000000 : Int) * 95319612719905819141 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P02AtanReduced - ((q11EdgeS000G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (395193315000000000) (95319612719905819141) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395193315000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95319612719905819141 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P02AtanReduced * ((q11EdgeS000G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P02AtanReduced * ((q11EdgeS000G004082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395193315000000000 : Int) * 1 * (95319612719905819141 : Int) = (395193315000000000 : Int) * 95319612719905819141 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P02AtanReduced - ((q11EdgeS000G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P02AtanReduced * ((q11EdgeS000G004082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395193315000000000) (95319612719905819141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P02AtanRatio = N3.frac (395193315000000000) (95319612719905819141) := rfl
  have hInt35 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (95319612719905819141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395193315000000000 : Int) * 95319612719905819141 = (395193315000000000 : Int) * 95319612719905819141 := rfl
  have hBridge38 : ((q11EdgeS000G004082P02AtanReduced - ((q11EdgeS000G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P02AtanReduced * ((q11EdgeS000G004082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P02AtanDown_exact : rdn q11EdgeS000G004082P02AtanRatio = q11EdgeS000G004082P02AtanDown := by
  have hBridge1 : q11EdgeS000G004082P02AtanRatio = N3.frac (395193315000000000) (95319612719905819141) := rfl
  have hInt2 : 0 < (95319612719905819141 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4558554453 : Int) * 95319612719905819141 ≤ (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39281403854181815127 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 < ((4558554453 : Int)+1) * 95319612719905819141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56038208865724004013 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P02AtanRatio) = N3.frac (4558554453) 1099511627776 := root129_rdn_cert (4558554453 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4558554453 : Int) * 1099511627776 = (4558554453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P02AtanRatio) = q11EdgeS000G004082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P02AtanUp_exact : rup q11EdgeS000G004082P02AtanRatio = q11EdgeS000G004082P02AtanUp := by
  have hBridge1 : q11EdgeS000G004082P02AtanRatio = N3.frac (395193315000000000) (95319612719905819141) := rfl
  have hInt2 : 0 < (95319612719905819141 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4558554454 : Int)-1) * 95319612719905819141 < (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39281403854181815126 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 ≤ (4558554454 : Int) * 95319612719905819141 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56038208865724004014 rfl
  have hBridge5 : (rup q11EdgeS000G004082P02AtanRatio) = N3.frac (4558554454) 1099511627776 := root129_rup_cert (4558554454 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P02AtanUp = N3.frac (2279277227) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4558554454 : Int) * 549755813888 = (2279277227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P02AtanRatio) = q11EdgeS000G004082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P02AtanH0 : Rat := ((994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G004082P02AtanH1 : Rat := ((822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G004082P02AtanH2 : Rat := ((136045553626389646137840826613965852336027605098541737253656613590401505957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G004082P02AtanH3 : Rat := ((16076303081126860482208440353915830323415947099351 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G004082P02AtanH4 : Rat := ((13297996991992612226605055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P02AtanP1 : Rat := ((20780418700966129209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082P02AtanP2 : Rat := ((431825801387462828963573022248482965681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082P02AtanP3 : Rat := ((8973520958711718036469795015811370560467576883783358676329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082P02AtanP4 : Rat := ((186473522743924494099969284137338996678387897352249860111270700197625023793761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082P02AtanP5 : Rat := ((3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082P02AtanP6 : Rat := ((80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082P02AtanH6_exact : hsum (-q11EdgeS000G004082P02AtanDown ^ 2) 6 0 = q11EdgeS000G004082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge8 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (-20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P02AtanH5_exact : hsum (-q11EdgeS000G004082P02AtanDown ^ 2) 5 1 = q11EdgeS000G004082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge8 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (-20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-20780418700966129209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH6)) = q11EdgeS000G004082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P02AtanDown ^ 2) 5 0 q11EdgeS000G004082P02AtanH6 q11EdgeS000G004082P02AtanH5 q11EdgeS000G004082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1275aaa8615c56cb : q11EdgeS000G004082P02AtanH4 = N3.frac (13297996991992612226605055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanH4_exact : hsum (-q11EdgeS000G004082P02AtanDown ^ 2) 4 2 = q11EdgeS000G004082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge8 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (-20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P02AtanH4 = N3.frac (13297996991992612226605055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1275aaa8615c56cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20780418700966129209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-20780418700966129209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH5) = N3.frac (-20780418700966129209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-20780418700966129209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297996991992612226605055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH5)) = N3.frac (13297996991992612226605055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297996991992612226605055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297996991992612226605055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH5)) = q11EdgeS000G004082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P02AtanDown ^ 2) 4 1 q11EdgeS000G004082P02AtanH5 q11EdgeS000G004082P02AtanH4 q11EdgeS000G004082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1e351e4f33588e22 : q11EdgeS000G004082P02AtanH3 = N3.frac (16076303081126860482208440353915830323415947099351) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanH3_exact : hsum (-q11EdgeS000G004082P02AtanDown ^ 2) 3 3 = q11EdgeS000G004082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge8 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (-20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P02AtanH3 = N3.frac (16076303081126860482208440353915830323415947099351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e351e4f33588e22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P02AtanH4 = N3.frac (13297996991992612226605055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1275aaa8615c56cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20780418700966129209 : Int) * (13297996991992612226605055 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-30704216153088290298972280468984685615839055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH4) = N3.frac (-30704216153088290298972280468984685615839055) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-30704216153088290298972280468984685615839055 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076303081126860482208440353915830323415947099351 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH4)) = N3.frac (16076303081126860482208440353915830323415947099351) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076303081126860482208440353915830323415947099351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076303081126860482208440353915830323415947099351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH4)) = q11EdgeS000G004082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P02AtanDown ^ 2) 3 2 q11EdgeS000G004082P02AtanH4 q11EdgeS000G004082P02AtanH3 q11EdgeS000G004082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_509b0e37d9ed5c02 : q11EdgeS000G004082P02AtanH2 = N3.frac (136045553626389646137840826613965852336027605098541737253656613590401505957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanH2_exact : hsum (-q11EdgeS000G004082P02AtanDown ^ 2) 2 4 = q11EdgeS000G004082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge8 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (-20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P02AtanH2 = N3.frac (136045553626389646137840826613965852336027605098541737253656613590401505957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_509b0e37d9ed5c02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P02AtanH3 = N3.frac (16076303081126860482208440353915830323415947099351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e351e4f33588e22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-20780418700966129209 : Int) * (16076303081126860482208440353915830323415947099351 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-334072309189448014616188647774676537730992176184504341412781826043359 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH3) = N3.frac (-334072309189448014616188647774676537730992176184504341412781826043359) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-334072309189448014616188647774676537730992176184504341412781826043359 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136045553626389646137840826613965852336027605098541737253656613590401505957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH3)) = N3.frac (136045553626389646137840826613965852336027605098541737253656613590401505957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136045553626389646137840826613965852336027605098541737253656613590401505957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136045553626389646137840826613965852336027605098541737253656613590401505957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH3)) = q11EdgeS000G004082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P02AtanDown ^ 2) 2 3 q11EdgeS000G004082P02AtanH3 q11EdgeS000G004082P02AtanH2 q11EdgeS000G004082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e1ebc424cb209df : q11EdgeS000G004082P02AtanH1 = N3.frac (822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanH1_exact : hsum (-q11EdgeS000G004082P02AtanDown ^ 2) 1 5 = q11EdgeS000G004082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge8 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (-20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P02AtanH1 = N3.frac (822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e1ebc424cb209df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P02AtanH2 = N3.frac (136045553626389646137840826613965852336027605098541737253656613590401505957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_509b0e37d9ed5c02
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-20780418700966129209 : Int) * (136045553626389646137840826613965852336027605098541737253656613590401505957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2827083566761117799202201201341255741829483705976369211872391032099014691342717452842645198013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH2) = N3.frac (-2827083566761117799202201201341255741829483705976369211872391032099014691342717452842645198013) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2827083566761117799202201201341255741829483705976369211872391032099014691342717452842645198013 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH2)) = N3.frac (822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH2)) = q11EdgeS000G004082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P02AtanDown ^ 2) 1 4 q11EdgeS000G004082P02AtanH2 q11EdgeS000G004082P02AtanH1 q11EdgeS000G004082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4f1ec202493b7475 : q11EdgeS000G004082P02AtanH0 = N3.frac (994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanH0_exact : hsum (-q11EdgeS000G004082P02AtanDown ^ 2) 0 6 = q11EdgeS000G004082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge8 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (-20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P02AtanH0 = N3.frac (994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f1ec202493b7475
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P02AtanH1 = N3.frac (822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e1ebc424cb209df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-20780418700966129209 : Int) * (822346527578850098368685750271673540354815752656193387321975401838458297381472583606481875534987721 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-5696235053458031769617042663345175157521320464733521153058796109182774635123920256847366095344416014474078946238147563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH1) = N3.frac (-5696235053458031769617042663345175157521320464733521153058796109182774635123920256847366095344416014474078946238147563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-5696235053458031769617042663345175157521320464733521153058796109182774635123920256847366095344416014474078946238147563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH1)) = N3.frac (994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P02AtanDown ^ 2)) * q11EdgeS000G004082P02AtanH1)) = q11EdgeS000G004082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P02AtanDown ^ 2) 0 5 q11EdgeS000G004082P02AtanH1 q11EdgeS000G004082P02AtanH0 q11EdgeS000G004082P02AtanH1_exact hBridge33
theorem q11EdgeS000G004082P02AtanP0_exact : (q11EdgeS000G004082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92aefbf77013c81b : q11EdgeS000G004082P02AtanP1 = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanP1_exact : (q11EdgeS000G004082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P02AtanP1 = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92aefbf77013c81b
  have hBridge2 : q11EdgeS000G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge10 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (20780418700966129209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P02AtanP0 * (q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20780418700966129209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (20780418700966129209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P02AtanP0 * (q11EdgeS000G004082P02AtanDown ^ 2)) = q11EdgeS000G004082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02AtanDown ^ 2) 0 q11EdgeS000G004082P02AtanP0 q11EdgeS000G004082P02AtanP1 q11EdgeS000G004082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_703e3b82f10f5798 : q11EdgeS000G004082P02AtanP2 = N3.frac (431825801387462828963573022248482965681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanP2_exact : (q11EdgeS000G004082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P02AtanP2 = N3.frac (431825801387462828963573022248482965681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_703e3b82f10f5798
  have hBridge2 : q11EdgeS000G004082P02AtanP1 = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92aefbf77013c81b
  have hBridge3 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge10 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20780418700966129209 : Int) * (20780418700966129209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (431825801387462828963573022248482965681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P02AtanP1 * (q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (431825801387462828963573022248482965681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (431825801387462828963573022248482965681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (431825801387462828963573022248482965681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P02AtanP1 * (q11EdgeS000G004082P02AtanDown ^ 2)) = q11EdgeS000G004082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02AtanDown ^ 2) 1 q11EdgeS000G004082P02AtanP1 q11EdgeS000G004082P02AtanP2 q11EdgeS000G004082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6e5c9bd3a91ae1db : q11EdgeS000G004082P02AtanP3 = N3.frac (8973520958711718036469795015811370560467576883783358676329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanP3_exact : (q11EdgeS000G004082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P02AtanP3 = N3.frac (8973520958711718036469795015811370560467576883783358676329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e5c9bd3a91ae1db
  have hBridge2 : q11EdgeS000G004082P02AtanP2 = N3.frac (431825801387462828963573022248482965681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_703e3b82f10f5798
  have hBridge3 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge10 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (431825801387462828963573022248482965681 : Int) * (20780418700966129209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8973520958711718036469795015811370560467576883783358676329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P02AtanP2 * (q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (8973520958711718036469795015811370560467576883783358676329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8973520958711718036469795015811370560467576883783358676329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8973520958711718036469795015811370560467576883783358676329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P02AtanP2 * (q11EdgeS000G004082P02AtanDown ^ 2)) = q11EdgeS000G004082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02AtanDown ^ 2) 2 q11EdgeS000G004082P02AtanP2 q11EdgeS000G004082P02AtanP3 q11EdgeS000G004082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cbd812fc307324f7 : q11EdgeS000G004082P02AtanP4 = N3.frac (186473522743924494099969284137338996678387897352249860111270700197625023793761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanP4_exact : (q11EdgeS000G004082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P02AtanP4 = N3.frac (186473522743924494099969284137338996678387897352249860111270700197625023793761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cbd812fc307324f7
  have hBridge2 : q11EdgeS000G004082P02AtanP3 = N3.frac (8973520958711718036469795015811370560467576883783358676329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e5c9bd3a91ae1db
  have hBridge3 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge10 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8973520958711718036469795015811370560467576883783358676329 : Int) * (20780418700966129209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (186473522743924494099969284137338996678387897352249860111270700197625023793761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P02AtanP3 * (q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (186473522743924494099969284137338996678387897352249860111270700197625023793761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186473522743924494099969284137338996678387897352249860111270700197625023793761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (186473522743924494099969284137338996678387897352249860111270700197625023793761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P02AtanP3 * (q11EdgeS000G004082P02AtanDown ^ 2)) = q11EdgeS000G004082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02AtanDown ^ 2) 3 q11EdgeS000G004082P02AtanP3 q11EdgeS000G004082P02AtanP4 q11EdgeS000G004082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_53e4ea6cd4ff6dd2 : q11EdgeS000G004082P02AtanP5 = N3.frac (3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanP5_exact : (q11EdgeS000G004082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P02AtanP5 = N3.frac (3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53e4ea6cd4ff6dd2
  have hBridge2 : q11EdgeS000G004082P02AtanP4 = N3.frac (186473522743924494099969284137338996678387897352249860111270700197625023793761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cbd812fc307324f7
  have hBridge3 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge10 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186473522743924494099969284137338996678387897352249860111270700197625023793761 : Int) * (20780418700966129209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P02AtanP4 * (q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P02AtanP4 * (q11EdgeS000G004082P02AtanDown ^ 2)) = q11EdgeS000G004082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02AtanDown ^ 2) 4 q11EdgeS000G004082P02AtanP4 q11EdgeS000G004082P02AtanP5 q11EdgeS000G004082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_acc98267f40f3292 : q11EdgeS000G004082P02AtanP6 = N3.frac (80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanP6_exact : (q11EdgeS000G004082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P02AtanP6 = N3.frac (80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acc98267f40f3292
  have hBridge2 : q11EdgeS000G004082P02AtanP5 = N3.frac (3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53e4ea6cd4ff6dd2
  have hBridge3 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4558554453 : Int) * (4558554453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20780418700966129209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P02AtanDown ^ 2) = (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanDown) := pow_two q11EdgeS000G004082P02AtanDown
  have hBridge10 : (q11EdgeS000G004082P02AtanDown ^ 2) = N3.frac (20780418700966129209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3874997879262881385611072662553701146222713320218118006792736090868483353598623635647172494065049 : Int) * (20780418700966129209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P02AtanP5 * (q11EdgeS000G004082P02AtanDown ^ 2)) = N3.frac (80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P02AtanP5 * (q11EdgeS000G004082P02AtanDown ^ 2)) = q11EdgeS000G004082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P02AtanDown ^ 2) 5 q11EdgeS000G004082P02AtanP5 q11EdgeS000G004082P02AtanP6 q11EdgeS000G004082P02AtanP5_exact hBridge19
def q11EdgeS000G004082P02AtanSeries : QI := ⟨((71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Rat) / (5005 * 2 ^ 520)), ((71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G004082P02AtanShifted : QI := ⟨((71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Rat) / (5005 * 2 ^ 520)), ((71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G004082P02AtanPositive : QI := ⟨((513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423 : Rat) / (95462799072265625 * 2 ^ 520)), ((513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G004082P02AtanValue : QI := ⟨((1722550297843 : Rat) / 1099511627776), ((1722550297845 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ccd3476ddb8903f8 : q11EdgeS000G004082P02AtanSeries.lo = N3.frac (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d092652eab237319 : q11EdgeS000G004082P02AtanSeries.hi = N3.frac (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanSeries_exact : atser q11EdgeS000G004082P02AtanRatio = q11EdgeS000G004082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P02AtanRatio q11EdgeS000G004082P02AtanDown q11EdgeS000G004082P02AtanUp q11EdgeS000G004082P02AtanH0 q11EdgeS000G004082P02AtanP6 q11EdgeS000G004082P02AtanSeries
    q11EdgeS000G004082P02AtanDown_exact q11EdgeS000G004082P02AtanUp_exact q11EdgeS000G004082P02AtanH0_exact q11EdgeS000G004082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P02AtanDown = N3.frac (4558554453) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P02AtanUp = N3.frac (2279277227) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082P02AtanH0 = N3.frac (994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f1ec202493b7475
  have hBridge7 : q11EdgeS000G004082P02AtanP6 = N3.frac (80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acc98267f40f3292
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4558554453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4558554453 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4558554453 : Int) * (994160506828406348985759264178496226441779208918786318918650793472040151701848736012156613646757720686808247130561546802197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (4531934805399368669062504927306887359889868958059550689462093719333951964535258083880637993272827976648979953314145811565723044533241 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanH0) = N3.frac (4531934805399368669062504927306887359889868958059550689462093719333951964535258083880637993272827976648979953314145811565723044533241) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4558554453 : Int) * (80524078396438471197403170380130970666292437452622210865058594144219653468176070837906395454391490220793922984916241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (367073396147805692217434464372663739054039767749874955865617836442052225527470921506181640195795286151306090818228982242571173 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanP6) = N3.frac (367073396147805692217434464372663739054039767749874955865617836442052225527470921506181640195795286151306090818228982242571173) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (367073396147805692217434464372663739054039767749874955865617836442052225527470921506181640195795286151306090818228982242571173 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (367073396147805692217434464372663739054039767749874955865617836442052225527470921506181640195795286151306090818228982242571173 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanP6) / (13 : Rat)) = N3.frac (367073396147805692217434464372663739054039767749874955865617836442052225527470921506181640195795286151306090818228982242571173) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4531934805399368669062504927306887359889868958059550689462093719333951964535258083880637993272827976648979953314145811565723044533241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (367073396147805692217434464372663739054039767749874955865617836442052225527470921506181640195795286151306090818228982242571173 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanH0) - ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanP6) / (13 : Rat))) = N3.frac (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4531934805399368669062504927306887359889868958059550689462093719333951964535258083880637993272827976648979953314145811565723044533241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (367073396147805692217434464372663739054039767749874955865617836442052225527470921506181640195795286151306090818228982242571173 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (71224048987747457614723781387035435966270597857384610753106782685067427133788674558631911484648886325872588866354114571917356348849049922039018343063509855013 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanH0) + ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanP6) / (13 : Rat))) = N3.frac (71224048987747457614723781387035435966270597857384610753106782685067427133788674558631911484648886325872588866354114571917356348849049922039018343063509855013) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2279277227 : Int) * 1099511627776 - (4558554453 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082P02AtanUp - q11EdgeS000G004082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((71224048987747457614723781387035435966270597857384610753106782685067427133788674558631911484648886325872588866354114571917356348849049922039018343063509855013 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanH0) + ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P02AtanUp - q11EdgeS000G004082P02AtanDown)) = N3.frac (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P02AtanSeries.lo = N3.frac (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccd3476ddb8903f8
  have hBridge52 : q11EdgeS000G004082P02AtanSeries.hi = N3.frac (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d092652eab237319
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanH0) - ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanP6) / (13 : Rat))) = q11EdgeS000G004082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanH0) + ((q11EdgeS000G004082P02AtanDown * q11EdgeS000G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P02AtanUp - q11EdgeS000G004082P02AtanDown)) = q11EdgeS000G004082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1b75ebfdcb07209c : q11EdgeS000G004082P02AtanShifted.lo = N3.frac (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13a87b9bfa56f931 : q11EdgeS000G004082P02AtanShifted.hi = N3.frac (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanShifted_exact : atanS q11EdgeS000G004082P02AtanReduced = q11EdgeS000G004082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P02AtanReduced q11EdgeS000G004082P02AtanRatio q11EdgeS000G004082P02AtanIndex q11EdgeS000G004082P02AtanSeries q11EdgeS000G004082P02AtanShifted
    q11EdgeS000G004082P02AtanIndex_exact q11EdgeS000G004082P02AtanRatio_exact q11EdgeS000G004082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P02AtanSeries.lo = N3.frac (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccd3476ddb8903f8
  have hBridge5 : q11EdgeS000G004082P02AtanSeries.hi = N3.frac (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d092652eab237319
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P02AtanSeries.lo) = N3.frac (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P02AtanSeries.hi) = N3.frac (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P02AtanShifted.lo = N3.frac (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b75ebfdcb07209c
  have hBridge17 : q11EdgeS000G004082P02AtanShifted.hi = N3.frac (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13a87b9bfa56f931
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P02AtanSeries.lo) = q11EdgeS000G004082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P02AtanSeries.hi) = q11EdgeS000G004082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9477a3ca18aa9b45 : q11EdgeS000G004082P02AtanPositive.lo = N3.frac (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5abaf57796082b86 : q11EdgeS000G004082P02AtanPositive.hi = N3.frac (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P02AtanPositive_exact : atanP q11EdgeS000G004082P02AtanMagnitude = q11EdgeS000G004082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P02AtanMagnitude q11EdgeS000G004082P02AtanReduced q11EdgeS000G004082P02AtanShifted q11EdgeS000G004082P02AtanPositive
    q11EdgeS000G004082P02AtanReduced_exact q11EdgeS000G004082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P02AtanMagnitude = N3.frac (95319612719905819141) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (1 : Int) * 395193315000000000 < (95319612719905819141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94924419404905819140 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P02AtanShifted.lo = N3.frac (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b75ebfdcb07209c
  have hBridge24 : q11EdgeS000G004082P02AtanShifted.hi = N3.frac (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13a87b9bfa56f931
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (71224049003371809109055322505100330101385395217656344457144963295117507716713660111424838413351018371705366182009048362179996496440767040313856211021492185893 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P02AtanShifted.hi) = N3.frac (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (71224048987747457614723781386752789451236787474377186215539831605995816512621270842615385750588506112216436256794354708966593978512544232108982026736730051803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P02AtanShifted.lo) = N3.frac (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P02AtanPositive.lo = N3.frac (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9477a3ca18aa9b45
  have hBridge46 : q11EdgeS000G004082P02AtanPositive.hi = N3.frac (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5abaf57796082b86
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P02AtanShifted.hi) = q11EdgeS000G004082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P02AtanShifted.lo) = q11EdgeS000G004082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P02AtanValue_exact : atanI q11EdgeS000G004082P02AtanArgument = q11EdgeS000G004082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P02AtanArgument q11EdgeS000G004082P02AtanMagnitude q11EdgeS000G004082P02AtanPositive q11EdgeS000G004082P02AtanValue
    q11EdgeS000G004082P02AtanMagnitude_exact q11EdgeS000G004082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P02AtanArgument = N3.frac (95319612719905819141) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (0 : Int) * 395193315000000000 ≤ (95319612719905819141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95319612719905819141 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P02AtanPositive.lo = N3.frac (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9477a3ca18aa9b45
  have hBridge10 : q11EdgeS000G004082P02AtanPositive.hi = N3.frac (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5abaf57796082b86
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1722550297843 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 258484456815669565238874038863956711102822984893348684356713422733529814862531023055524144290664269183924190848358474367831436039639496015705090940128884728901416527748661248 rfl
  have hInt13 : (513338686374222636766331688810518005271106086023237294352898253843677530248882196765167220129295797622213550354294600228168456034832156527568324920152638768151498226442437423 : Int) * 1099511627776 < ((1722550297843 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 69181943034734235949446249788485964034062883915562101070564043212893178157576899888291191951158736946879566232810288740191211340603631828933094671567652871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P02AtanPositive.lo) = N3.frac (1722550297843) 1099511627776 := root129_rdn_cert (1722550297843 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1722550297845 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 258484458617034648579897397584258184703737985022851476418572706201096976514825680118749832424702437474356785212255979050252638253453640952898397714222473407319828135344603135 rfl
  have hInt17 : (513338686374520647622582972872726787366230514610040446263159197082549386940989218350667337655255302390807766842732083896922400863136716751040812618881795579671022467489201361 : Int) * 1099511627776 ≤ (1722550297845 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69181941233369152608422891068184490433147883786059309008704759745326016505282242825065503817120568656446971868912784057770009126789486891739787897474064192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G004082P02AtanPositive.hi) = N3.frac (1722550297845) 1099511627776 := root129_rup_cert (1722550297845 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P02AtanValue.lo = N3.frac (1722550297843) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G004082P02AtanValue.hi = N3.frac (1722550297845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722550297843 : Int) * 1099511627776 = (1722550297843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P02AtanPositive.lo) = q11EdgeS000G004082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722550297845 : Int) * 1099511627776 = (1722550297845 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P02AtanPositive.hi) = q11EdgeS000G004082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P02 : EV := ⟨⟨((-182513378457 : Rat) / 274877906944), ((-730053513825 : Rat) / 1099511627776)⟩, ⟨((1418830180145 : Rat) / 2199023255552), ((1418830180147 : Rat) / 2199023255552)⟩, ⟨((1722550297843 : Rat) / 1099511627776), ((1722550297845 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G004082P02AtU_exact : edge q11EdgeS000G004082P02U q11EdgeS000G004082Y = q11EdgeS000G004082P02 := by
  refine q11Edge082_exact q11EdgeS000G004082P02U q11EdgeS000G004082Y q11EdgeS000G004082P02LogArgument q11EdgeS000G004082P02AtanArgument q11EdgeS000G004082P02LogValue q11EdgeS000G004082P02AtanValue q11EdgeS000G004082P02
    q11EdgeS000G004082P02LogArgument_exact q11EdgeS000G004082P02AtanArgument_exact q11EdgeS000G004082P02LogValue_exact q11EdgeS000G004082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P02U = N3.frac (95319612719905819141) (50000595632258045000) := rfl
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
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (95319612719905819141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95319612719905819141 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P02LogValue.lo = N3.frac (1418830180145) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G004082P02LogValue.hi = N3.frac (1418830180147) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418830180145 : Int) * (2199023255552 : Int) = (1418830180145 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.lo) = N3.frac (1418830180145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418830180147 : Int) * (2199023255552 : Int) = (1418830180147 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.hi) = N3.frac (1418830180147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P02AtanValue.lo = N3.frac (1722550297843) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G004082P02AtanValue.hi = N3.frac (1722550297845) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418830180145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780193075407 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780193075407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (95319612719905819141 : Int) * (-780193075407 : Int) * (109952472586787197904842915840000 : Int) = (-74367701794547517123012316965387 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.lo) - (1 : Rat))) = N3.frac (-74367701794547517123012316965387) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (1722550297843 : Int) * (171800738416854996726317056 : Int) = (2127313632683789123578125 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P02AtanValue.lo) = N3.frac (2127313632683789123578125) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-74367701794547517123012316965387 : Int) * 171800738416854996726317056 + (2127313632683789123578125 : Int) * 109952472586787197904842915840000) * (109952472586787197904842915840000 : Int) = (-73006221069629892083922316965387 : Int) * 109952472586787197904842915840000 * 171800738416854996726317056 := rfl
  have hBridge57 : ((q11EdgeS000G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P02AtanValue.lo)) = N3.frac (-73006221069629892083922316965387) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418830180147 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780193075405 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780193075405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (95319612719905819141 : Int) * (-780193075405 : Int) * (21990494517357439580968583168000 : Int) = (-14873540358871375579514501065421 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.hi) - (1 : Rat))) = N3.frac (-14873540358871375579514501065421) (21990494517357439580968583168000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (1722550297845 : Int) * (171800738416854996726317056 : Int) = (2127313632686259081796875 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P02AtanValue.hi) = N3.frac (2127313632686259081796875) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-14873540358871375579514501065421 : Int) * 171800738416854996726317056 + (2127313632686259081796875 : Int) * 21990494517357439580968583168000) * (21990494517357439580968583168000 : Int) = (-14601244213887534417044501065421 : Int) * 21990494517357439580968583168000 * 171800738416854996726317056 := rfl
  have hBridge77 : ((q11EdgeS000G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P02AtanValue.hi)) = N3.frac (-14601244213887534417044501065421) (21990494517357439580968583168000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109952472586787197904842915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-730053513828 : Int) * 109952472586787197904842915840000 ≤ (-73006221069629892083922316965387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17568032655966762019199215730688 rfl
  have hInt80 : (-73006221069629892083922316965387 : Int) * 1099511627776 < ((-730053513828 : Int)+1) * 109952472586787197904842915840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92384439930820435885643700109311 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P02AtanValue.lo))) = N3.frac (-730053513828) 1099511627776 := root129_rdn_cert (-730053513828 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21990494517357439580968583168000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-730053513825 : Int)-1) * 21990494517357439580968583168000 < (-14601244213887534417044501065421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1802242228784572840308904034303 rfl
  have hInt84 : (-14601244213887534417044501065421 : Int) * 1099511627776 ≤ (-730053513825 : Int) * 21990494517357439580968583168000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20188252288572866740659679133696 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P02AtanValue.hi))) = N3.frac (-730053513825) 1099511627776 := root129_rup_cert (-730053513825 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P02.g.lo = N3.frac (-182513378457) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-730053513828 : Int) * 274877906944 = (-182513378457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P02AtanValue.lo))) = q11EdgeS000G004082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P02.g.hi = N3.frac (-730053513825) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-730053513825 : Int) * 1099511627776 = (-730053513825 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P02AtanValue.hi))) = q11EdgeS000G004082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P02.l.lo = N3.frac (1418830180145) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418830180145 : Int) * 2199023255552 = (1418830180145 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.lo) = q11EdgeS000G004082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P02.l.hi = N3.frac (1418830180147) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418830180147 : Int) * 2199023255552 = (1418830180147 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P02LogValue.hi) = q11EdgeS000G004082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P02.a.lo = N3.frac (1722550297843) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722550297843 : Int) * 1099511627776 = (1722550297843 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G004082P02AtanValue.lo = q11EdgeS000G004082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P02.a.hi = N3.frac (1722550297845) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722550297845 : Int) * 1099511627776 = (1722550297845 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G004082P02AtanValue.hi = q11EdgeS000G004082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P02_exact : edge (q11EdgeS000G004082X - pinnedEdge 2) q11EdgeS000G004082Y = q11EdgeS000G004082P02 := by
  rw [q11EdgeS000G004082P02U_exact]
  exact q11EdgeS000G004082P02AtU_exact

end Li2Lean.P0.Q11Data
end
