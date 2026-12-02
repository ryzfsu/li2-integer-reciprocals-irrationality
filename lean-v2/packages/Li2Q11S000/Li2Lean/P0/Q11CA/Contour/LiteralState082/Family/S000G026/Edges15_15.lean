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
def q11EdgeS000G026082E2U : Rat := ((81102294823008988369 : Rat) / 200082645882704405000)
def q11EdgeS000G026082E2LogArgument : Rat := ((6664262880256304608134231908164777280161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082E2AtanArgument : Rat := ((81102294823008988369 : Rat) / 9310244610000000000)
theorem q11EdgeS000G026082E2U_exact : q11EdgeS000G026082X - 2 = q11EdgeS000G026082E2U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 1 - (2 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (81102294823008988369 : Int) * 200082645882704405000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082X - (2 : Rat)) = N3.frac (81102294823008988369) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082E2U = N3.frac (81102294823008988369) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81102294823008988369 : Int) * 200082645882704405000 = (81102294823008988369 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X - (2 : Rat)) = q11EdgeS000G026082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082E2LogArgument_exact : q11EdgeS000G026082E2U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082E2LogArgument := by
  have hBridge1 : q11EdgeS000G026082E2U = N3.frac (81102294823008988369) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81102294823008988369 : Int) * (81102294823008988369 : Int) * (40033065183423689990269516606404025000000 : Int) = (6577582225558270556034231908164777280161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082E2U * q11EdgeS000G026082E2U) = N3.frac (6577582225558270556034231908164777280161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2U ^ 2) = (q11EdgeS000G026082E2U * q11EdgeS000G026082E2U) := pow_two q11EdgeS000G026082E2U
  have hBridge8 : (q11EdgeS000G026082E2U ^ 2) = N3.frac (6577582225558270556034231908164777280161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6577582225558270556034231908164777280161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (6664262880256304608134231908164777280161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082E2U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (6664262880256304608134231908164777280161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082E2LogArgument = N3.frac (6664262880256304608134231908164777280161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6664262880256304608134231908164777280161 : Int) * 40033065183423689990269516606404025000000 = (6664262880256304608134231908164777280161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082E2U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082E2AtanArgument_exact : q11EdgeS000G026082E2U / q11EdgeS000G026082Y = q11EdgeS000G026082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G026082E2U = N3.frac (81102294823008988369) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81102294823008988369 : Int) * 40016529176540881 * (9310244610000000000 : Int) = (81102294823008988369 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082E2U / q11EdgeS000G026082Y) = N3.frac (81102294823008988369) (9310244610000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082E2AtanArgument = N3.frac (81102294823008988369) (9310244610000000000) := rfl
  have hInt10 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81102294823008988369 : Int) * 9310244610000000000 = (81102294823008988369 : Int) * 9310244610000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082E2U / q11EdgeS000G026082Y) = q11EdgeS000G026082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082E2LogK : Int := -3
def q11EdgeS000G026082E2LogDown : Rat := ((732138245605 : Rat) / 549755813888)
def q11EdgeS000G026082E2LogUp : Rat := ((1464276491211 : Rat) / 1099511627776)
def q11EdgeS000G026082E2LogY : Rat := ((182382431717 : Rat) / 1281894059493)
theorem q11EdgeS000G026082E2LogK_exact : logRed q11EdgeS000G026082E2LogArgument = q11EdgeS000G026082E2LogK := by
  have hBridge1 : q11EdgeS000G026082E2LogArgument = N3.frac (6664262880256304608134231908164777280161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17808628695077234944650898316841418009441 : Int) * 6664262880256304608134231908164777280161 + (-2964583966206323667853642762935428601384 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082E2LogArgument.num = (6664262880256304608134231908164777280161 : Int) ∧ q11EdgeS000G026082E2LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (17808628695077234944650898316841418009441) (-2964583966206323667853642762935428601384) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6664262880256304608134231908164777280161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6664262880256304608134231908164777280161 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6664262880256304608134231908164777280161 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6664262880256304608134231908164777280161 : Int) * 4 * (10008266295855922497567379151601006250000 : Int) = (6664262880256304608134231908164777280161 : Int) * 40033065183423689990269516606404025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G026082E2LogArgument / pow2z (-2 : Int)) = N3.frac (6664262880256304608134231908164777280161) (10008266295855922497567379151601006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (10008266295855922497567379151601006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10008266295855922497567379151601006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (6664262880256304608134231908164777280161 : Int) * 3 ≤ (4 : Int) * 10008266295855922497567379151601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20040276542654776165866820881909693159517 rfl
  have hBridge43 : (q11EdgeS000G026082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (10008266295855922497567379151601006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10008266295855922497567379151601006249999 rfl
  have hInt45 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt46 : (6664262880256304608134231908164777280161 : Int) * 3 < (2 : Int) * 10008266295855922497567379151601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23743950942931170732062578707680659516 rfl
  have hBridge47 : (q11EdgeS000G026082E2LogArgument / pow2z (-2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS000G026082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6664262880256304608134231908164777280161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS000G026082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS000G026082E2LogDown_exact : rdn (q11EdgeS000G026082E2LogArgument / pow2z q11EdgeS000G026082E2LogK) = q11EdgeS000G026082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G026082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G026082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G026082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G026082E2LogArgument = N3.frac (6664262880256304608134231908164777280161) (40033065183423689990269516606404025000000) := rfl
  have hInt11 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5004133147927961248783689575800503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6664262880256304608134231908164777280161 : Int) * 8 * (5004133147927961248783689575800503125000 : Int) = (6664262880256304608134231908164777280161 : Int) * 40033065183423689990269516606404025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082E2LogArgument / pow2z q11EdgeS000G026082E2LogK) = N3.frac (6664262880256304608134231908164777280161) (5004133147927961248783689575800503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (5004133147927961248783689575800503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1464276491210 : Int) * 5004133147927961248783689575800503125000 ≤ (6664262880256304608134231908164777280161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2176672558328283322718769310683070101936 rfl
  have hInt19 : (6664262880256304608134231908164777280161 : Int) * 1099511627776 < ((1464276491210 : Int)+1) * 5004133147927961248783689575800503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2827460589599677926064920265117433023063 rfl
  have hBridge20 : (rdn (q11EdgeS000G026082E2LogArgument / pow2z q11EdgeS000G026082E2LogK)) = N3.frac (1464276491210) 1099511627776 := root129_rdn_cert (1464276491210 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G026082E2LogDown = N3.frac (732138245605) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1464276491210 : Int) * 549755813888 = (732138245605 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G026082E2LogArgument / pow2z q11EdgeS000G026082E2LogK)) = q11EdgeS000G026082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G026082E2LogUp_exact : rup (q11EdgeS000G026082E2LogArgument / pow2z q11EdgeS000G026082E2LogK) = q11EdgeS000G026082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G026082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G026082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G026082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G026082E2LogArgument = N3.frac (6664262880256304608134231908164777280161) (40033065183423689990269516606404025000000) := rfl
  have hInt18 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5004133147927961248783689575800503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6664262880256304608134231908164777280161 : Int) * 8 * (5004133147927961248783689575800503125000 : Int) = (6664262880256304608134231908164777280161 : Int) * 40033065183423689990269516606404025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G026082E2LogArgument / pow2z q11EdgeS000G026082E2LogK) = N3.frac (6664262880256304608134231908164777280161) (5004133147927961248783689575800503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (5004133147927961248783689575800503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1464276491211 : Int)-1) * 5004133147927961248783689575800503125000 < (6664262880256304608134231908164777280161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2176672558328283322718769310683070101935 rfl
  have hInt26 : (6664262880256304608134231908164777280161 : Int) * 1099511627776 ≤ (1464276491211 : Int) * 5004133147927961248783689575800503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2827460589599677926064920265117433023064 rfl
  have hBridge27 : (rup (q11EdgeS000G026082E2LogArgument / pow2z q11EdgeS000G026082E2LogK)) = N3.frac (1464276491211) 1099511627776 := root129_rup_cert (1464276491211 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G026082E2LogUp = N3.frac (1464276491211) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1464276491211 : Int) * 1099511627776 = (1464276491211 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G026082E2LogArgument / pow2z q11EdgeS000G026082E2LogK)) = q11EdgeS000G026082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G026082E2LogY_exact : logCoordinate q11EdgeS000G026082E2LogDown = q11EdgeS000G026082E2LogY := by
  have hBridge1 : q11EdgeS000G026082E2LogDown = N3.frac (732138245605) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732138245605 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182382431717 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082E2LogDown - (1 : Rat)) = N3.frac (182382431717) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732138245605 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1281894059493 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082E2LogDown + (1 : Rat)) = N3.frac (1281894059493) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182382431717 : Int) * 549755813888 * (1281894059493 : Int) = (182382431717 : Int) * 549755813888 * (1281894059493 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082E2LogDown - (1 : Rat)) / (q11EdgeS000G026082E2LogDown + (1 : Rat))) = N3.frac (182382431717) (1281894059493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082E2LogDown = ((q11EdgeS000G026082E2LogDown - (1 : Rat)) / (q11EdgeS000G026082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082E2LogDown = N3.frac (182382431717) (1281894059493) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt23 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182382431717 : Int) * 1281894059493 = (182382431717 : Int) * 1281894059493 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082E2LogDown = q11EdgeS000G026082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082E2LogH0 : Rat := ((4644494926063121570557420392573710570692723936992963013011858723544980048845350327359825829524262679343304627320459324703148 : Rat) / 4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865)
def q11EdgeS000G026082E2LogH1 : Rat := ((947274887197606229677509152979003088546003060826040170286357552940618705681949518301598713202843947 : Rat) / 2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385)
def q11EdgeS000G026082E2LogH2 : Rat := ((346686576472926935333883567901217275598143914873096827336562776008692399968 : Rat) / 1708336968750549163194063615969485014871389074739406011104405223646970929865)
def q11EdgeS000G026082E2LogH3 : Rat := ((30178454736025572759207578583979498440274360680391 : Rat) / 207921435537062845328875929925394625738458157866877)
def q11EdgeS000G026082E2LogH4 : Rat := ((2041682926665436529522260 : Rat) / 18075776177397873257587539)
def q11EdgeS000G026082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082E2LogP1 : Rat := ((33263351399006167568089 : Rat) / 1643252379763443023417049)
def q11EdgeS000G026082E2LogP2 : Rat := ((1106450546293765565170243369851918132451111921 : Rat) / 2700278383598218770504882206823306827772183868401)
def q11EdgeS000G026082E2LogP3 : Rat := ((36804253326991865186265018515453666476761423531430073432236527088969 : Rat) / 4437238879871556268036528872648013025639971622699755872998455126355768649)
def q11EdgeS000G026082E2LogP4 : Rat := ((1224232811393772256043526926330862018088754404600146176388696276853193972326005109268310241 : Rat) / 7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801)
def q11EdgeS000G026082E2LogP5 : Rat := ((40722086199584288052173896575241556640334382608862310694419011124813011325406022203942640339550151347381343499449 : Rat) / 11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249)
def q11EdgeS000G026082E2LogP6 : Rat := ((1354553062957391777438059630977398913526800671792503024624043210946779146007755585645283058631842823930123560916961679407032149241482961 : Rat) / 19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201)
theorem q11EdgeS000G026082E2LogH6_exact : hsum (q11EdgeS000G026082E2LogY ^ 2) 6 0 = q11EdgeS000G026082E2LogH6 := by
  have hBridge1 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt2 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge6 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge8 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082E2LogH5_exact : hsum (q11EdgeS000G026082E2LogY ^ 2) 5 1 = q11EdgeS000G026082E2LogH5 := by
  have hBridge1 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt2 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge6 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge8 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33263351399006167568089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1643252379763443023417049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH6)) = q11EdgeS000G026082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 5 0 q11EdgeS000G026082E2LogH6 q11EdgeS000G026082E2LogH5 q11EdgeS000G026082E2LogH6_exact hBridge32
theorem q11EdgeS000G026082E2LogH4_exact : hsum (q11EdgeS000G026082E2LogY ^ 2) 4 2 = q11EdgeS000G026082E2LogH4 := by
  have hBridge1 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt2 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge6 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge8 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E2LogH4 = N3.frac (2041682926665436529522260) (18075776177397873257587539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18075776177397873257587539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33263351399006167568089 : Int) * (1 : Int) * (18075776177397873257587539 : Int) = (33263351399006167568089 : Int) * 1643252379763443023417049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH5) = N3.frac (33263351399006167568089) (18075776177397873257587539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18075776177397873257587539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18075776177397873257587539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18075776177397873257587539 + (33263351399006167568089 : Int) * 9) * (18075776177397873257587539 : Int) = (2041682926665436529522260 : Int) * 9 * 18075776177397873257587539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH5)) = N3.frac (2041682926665436529522260) (18075776177397873257587539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18075776177397873257587539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18075776177397873257587539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2041682926665436529522260 : Int) * 18075776177397873257587539 = (2041682926665436529522260 : Int) * 18075776177397873257587539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH5)) = q11EdgeS000G026082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 4 1 q11EdgeS000G026082E2LogH5 q11EdgeS000G026082E2LogH4 q11EdgeS000G026082E2LogH5_exact hBridge32
theorem q11EdgeS000G026082E2LogH3_exact : hsum (q11EdgeS000G026082E2LogY ^ 2) 3 3 = q11EdgeS000G026082E2LogH3 := by
  have hBridge1 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt2 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge6 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge8 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E2LogH3 = N3.frac (30178454736025572759207578583979498440274360680391) (207921435537062845328875929925394625738458157866877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E2LogH4 = N3.frac (2041682926665436529522260) (18075776177397873257587539) := rfl
  have hInt19 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18075776177397873257587539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29703062219580406475553704275056375105494022552411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33263351399006167568089 : Int) * (2041682926665436529522260 : Int) * (29703062219580406475553704275056375105494022552411 : Int) = (67913216635023754807696329846160476397191161140 : Int) * 1643252379763443023417049 * 18075776177397873257587539 := rfl
  have hBridge23 : ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH4) = N3.frac (67913216635023754807696329846160476397191161140) (29703062219580406475553704275056375105494022552411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29703062219580406475553704275056375105494022552411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207921435537062845328875929925394625738458157866877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29703062219580406475553704275056375105494022552411 + (67913216635023754807696329846160476397191161140 : Int) * 7) * (207921435537062845328875929925394625738458157866877 : Int) = (30178454736025572759207578583979498440274360680391 : Int) * 7 * 29703062219580406475553704275056375105494022552411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH4)) = N3.frac (30178454736025572759207578583979498440274360680391) (207921435537062845328875929925394625738458157866877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207921435537062845328875929925394625738458157866877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207921435537062845328875929925394625738458157866877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30178454736025572759207578583979498440274360680391 : Int) * 207921435537062845328875929925394625738458157866877 = (30178454736025572759207578583979498440274360680391 : Int) * 207921435537062845328875929925394625738458157866877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH4)) = q11EdgeS000G026082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 3 2 q11EdgeS000G026082E2LogH4 q11EdgeS000G026082E2LogH3 q11EdgeS000G026082E2LogH4_exact hBridge32
theorem q11EdgeS000G026082E2LogH2_exact : hsum (q11EdgeS000G026082E2LogY ^ 2) 2 4 = q11EdgeS000G026082E2LogH2 := by
  have hBridge1 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt2 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge6 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge8 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E2LogH2 = N3.frac (346686576472926935333883567901217275598143914873096827336562776008692399968) (1708336968750549163194063615969485014871389074739406011104405223646970929865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E2LogH3 = N3.frac (30178454736025572759207578583979498440274360680391) (207921435537062845328875929925394625738458157866877) := rfl
  have hInt19 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207921435537062845328875929925394625738458157866877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341667393750109832638812723193897002974277814947881202220881044729394185973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33263351399006167568089 : Int) * (30178454736025572759207578583979498440274360680391 : Int) * (341667393750109832638812723193897002974277814947881202220881044729394185973 : Int) = (1003836544563420539014168941464054524773219985043125023136346255859642799 : Int) * 1643252379763443023417049 * 207921435537062845328875929925394625738458157866877 := rfl
  have hBridge23 : ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH3) = N3.frac (1003836544563420539014168941464054524773219985043125023136346255859642799) (341667393750109832638812723193897002974277814947881202220881044729394185973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341667393750109832638812723193897002974277814947881202220881044729394185973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1708336968750549163194063615969485014871389074739406011104405223646970929865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 341667393750109832638812723193897002974277814947881202220881044729394185973 + (1003836544563420539014168941464054524773219985043125023136346255859642799 : Int) * 5) * (1708336968750549163194063615969485014871389074739406011104405223646970929865 : Int) = (346686576472926935333883567901217275598143914873096827336562776008692399968 : Int) * 5 * 341667393750109832638812723193897002974277814947881202220881044729394185973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH3)) = N3.frac (346686576472926935333883567901217275598143914873096827336562776008692399968) (1708336968750549163194063615969485014871389074739406011104405223646970929865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1708336968750549163194063615969485014871389074739406011104405223646970929865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1708336968750549163194063615969485014871389074739406011104405223646970929865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346686576472926935333883567901217275598143914873096827336562776008692399968 : Int) * 1708336968750549163194063615969485014871389074739406011104405223646970929865 = (346686576472926935333883567901217275598143914873096827336562776008692399968 : Int) * 1708336968750549163194063615969485014871389074739406011104405223646970929865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH3)) = q11EdgeS000G026082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 2 3 q11EdgeS000G026082E2LogH3 q11EdgeS000G026082E2LogH2 q11EdgeS000G026082E2LogH3_exact hBridge32
theorem q11EdgeS000G026082E2LogH1_exact : hsum (q11EdgeS000G026082E2LogY ^ 2) 1 5 = q11EdgeS000G026082E2LogH1 := by
  have hBridge1 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt2 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge6 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge8 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E2LogH1 = N3.frac (947274887197606229677509152979003088546003060826040170286357552940618705681949518301598713202843947) (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E2LogH2 = N3.frac (346686576472926935333883567901217275598143914873096827336562776008692399968) (1708336968750549163194063615969485014871389074739406011104405223646970929865) := rfl
  have hInt19 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1708336968750549163194063615969485014871389074739406011104405223646970929865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33263351399006167568089 : Int) * (346686576472926935333883567901217275598143914873096827336562776008692399968 : Int) * (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 : Int) = (11531957418537392873129057592788860984924317964970596889845117703676950106076496821264659461421152 : Int) * 1643252379763443023417049 * 1708336968750549163194063615969485014871389074739406011104405223646970929865 := rfl
  have hBridge23 : ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH2) = N3.frac (11531957418537392873129057592788860984924317964970596889845117703676950106076496821264659461421152) (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 + (11531957418537392873129057592788860984924317964970596889845117703676950106076496821264659461421152 : Int) * 3) * (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 : Int) = (947274887197606229677509152979003088546003060826040170286357552940618705681949518301598713202843947 : Int) * 3 * 2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH2)) = N3.frac (947274887197606229677509152979003088546003060826040170286357552940618705681949518301598713202843947) (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (947274887197606229677509152979003088546003060826040170286357552940618705681949518301598713202843947 : Int) * 2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 = (947274887197606229677509152979003088546003060826040170286357552940618705681949518301598713202843947 : Int) * 2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH2)) = q11EdgeS000G026082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 1 4 q11EdgeS000G026082E2LogH2 q11EdgeS000G026082E2LogH1 q11EdgeS000G026082E2LogH2_exact hBridge32
theorem q11EdgeS000G026082E2LogH0_exact : hsum (q11EdgeS000G026082E2LogY ^ 2) 0 6 = q11EdgeS000G026082E2LogH0 := by
  have hBridge1 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt2 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge6 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge8 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E2LogH0 = N3.frac (4644494926063121570557420392573710570692723936992963013011858723544980048845350327359825829524262679343304627320459324703148) (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E2LogH1 = N3.frac (947274887197606229677509152979003088546003060826040170286357552940618705681949518301598713202843947) (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385) := rfl
  have hInt19 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33263351399006167568089 : Int) * (947274887197606229677509152979003088546003060826040170286357552940618705681949518301598713202843947 : Int) * (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 : Int) = (31509537444307904751760280433398774013224930507922094163811356750556036052406805446685940135584804836922365176311564007283 : Int) * 1643252379763443023417049 * 2807228789337206510413140286158642682683236228583208720189537305710825266727619064441002161224268385 := rfl
  have hBridge23 : ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH1) = N3.frac (31509537444307904751760280433398774013224930507922094163811356750556036052406805446685940135584804836922365176311564007283) (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 + (31509537444307904751760280433398774013224930507922094163811356750556036052406805446685940135584804836922365176311564007283 : Int) * 1) * (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 : Int) = (4644494926063121570557420392573710570692723936992963013011858723544980048845350327359825829524262679343304627320459324703148 : Int) * 1 * 4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH1)) = N3.frac (4644494926063121570557420392573710570692723936992963013011858723544980048845350327359825829524262679343304627320459324703148) (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4644494926063121570557420392573710570692723936992963013011858723544980048845350327359825829524262679343304627320459324703148 : Int) * 4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 = (4644494926063121570557420392573710570692723936992963013011858723544980048845350327359825829524262679343304627320459324703148 : Int) * 4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082E2LogY ^ 2) * q11EdgeS000G026082E2LogH1)) = q11EdgeS000G026082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 0 5 q11EdgeS000G026082E2LogH1 q11EdgeS000G026082E2LogH0 q11EdgeS000G026082E2LogH1_exact hBridge32
theorem q11EdgeS000G026082E2LogP0_exact : (q11EdgeS000G026082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082E2LogP0 := by
  have hBridge1 : q11EdgeS000G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082E2LogP1_exact : (q11EdgeS000G026082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082E2LogP1 := by
  have hBridge1 : q11EdgeS000G026082E2LogP1 = N3.frac (33263351399006167568089) (1643252379763443023417049) := rfl
  have hBridge2 : q11EdgeS000G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt4 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge8 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge10 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33263351399006167568089 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1 * 1643252379763443023417049 := rfl
  have hBridge15 : (q11EdgeS000G026082E2LogP0 * (q11EdgeS000G026082E2LogY ^ 2)) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33263351399006167568089 : Int) * 1643252379763443023417049 = (33263351399006167568089 : Int) * 1643252379763443023417049 := rfl
  have hBridge19 : (q11EdgeS000G026082E2LogP0 * (q11EdgeS000G026082E2LogY ^ 2)) = q11EdgeS000G026082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 0 q11EdgeS000G026082E2LogP0 q11EdgeS000G026082E2LogP1 q11EdgeS000G026082E2LogP0_exact hBridge19
theorem q11EdgeS000G026082E2LogP2_exact : (q11EdgeS000G026082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082E2LogP2 := by
  have hBridge1 : q11EdgeS000G026082E2LogP2 = N3.frac (1106450546293765565170243369851918132451111921) (2700278383598218770504882206823306827772183868401) := rfl
  have hBridge2 : q11EdgeS000G026082E2LogP1 = N3.frac (33263351399006167568089) (1643252379763443023417049) := rfl
  have hBridge3 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt4 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge8 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge10 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge9.trans hBridge8
  have hInt11 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2700278383598218770504882206823306827772183868401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33263351399006167568089 : Int) * (33263351399006167568089 : Int) * (2700278383598218770504882206823306827772183868401 : Int) = (1106450546293765565170243369851918132451111921 : Int) * 1643252379763443023417049 * 1643252379763443023417049 := rfl
  have hBridge15 : (q11EdgeS000G026082E2LogP1 * (q11EdgeS000G026082E2LogY ^ 2)) = N3.frac (1106450546293765565170243369851918132451111921) (2700278383598218770504882206823306827772183868401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2700278383598218770504882206823306827772183868401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2700278383598218770504882206823306827772183868401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1106450546293765565170243369851918132451111921 : Int) * 2700278383598218770504882206823306827772183868401 = (1106450546293765565170243369851918132451111921 : Int) * 2700278383598218770504882206823306827772183868401 := rfl
  have hBridge19 : (q11EdgeS000G026082E2LogP1 * (q11EdgeS000G026082E2LogY ^ 2)) = q11EdgeS000G026082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 1 q11EdgeS000G026082E2LogP1 q11EdgeS000G026082E2LogP2 q11EdgeS000G026082E2LogP1_exact hBridge19
theorem q11EdgeS000G026082E2LogP3_exact : (q11EdgeS000G026082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082E2LogP3 := by
  have hBridge1 : q11EdgeS000G026082E2LogP3 = N3.frac (36804253326991865186265018515453666476761423531430073432236527088969) (4437238879871556268036528872648013025639971622699755872998455126355768649) := rfl
  have hBridge2 : q11EdgeS000G026082E2LogP2 = N3.frac (1106450546293765565170243369851918132451111921) (2700278383598218770504882206823306827772183868401) := rfl
  have hBridge3 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt4 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge8 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge10 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge9.trans hBridge8
  have hInt11 : (2700278383598218770504882206823306827772183868401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4437238879871556268036528872648013025639971622699755872998455126355768649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1106450546293765565170243369851918132451111921 : Int) * (33263351399006167568089 : Int) * (4437238879871556268036528872648013025639971622699755872998455126355768649 : Int) = (36804253326991865186265018515453666476761423531430073432236527088969 : Int) * 2700278383598218770504882206823306827772183868401 * 1643252379763443023417049 := rfl
  have hBridge15 : (q11EdgeS000G026082E2LogP2 * (q11EdgeS000G026082E2LogY ^ 2)) = N3.frac (36804253326991865186265018515453666476761423531430073432236527088969) (4437238879871556268036528872648013025639971622699755872998455126355768649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4437238879871556268036528872648013025639971622699755872998455126355768649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4437238879871556268036528872648013025639971622699755872998455126355768649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36804253326991865186265018515453666476761423531430073432236527088969 : Int) * 4437238879871556268036528872648013025639971622699755872998455126355768649 = (36804253326991865186265018515453666476761423531430073432236527088969 : Int) * 4437238879871556268036528872648013025639971622699755872998455126355768649 := rfl
  have hBridge19 : (q11EdgeS000G026082E2LogP2 * (q11EdgeS000G026082E2LogY ^ 2)) = q11EdgeS000G026082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 2 q11EdgeS000G026082E2LogP2 q11EdgeS000G026082E2LogP3 q11EdgeS000G026082E2LogP2_exact hBridge19
theorem q11EdgeS000G026082E2LogP4_exact : (q11EdgeS000G026082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082E2LogP4 := by
  have hBridge1 : q11EdgeS000G026082E2LogP4 = N3.frac (1224232811393772256043526926330862018088754404600146176388696276853193972326005109268310241) (7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801) := rfl
  have hBridge2 : q11EdgeS000G026082E2LogP3 = N3.frac (36804253326991865186265018515453666476761423531430073432236527088969) (4437238879871556268036528872648013025639971622699755872998455126355768649) := rfl
  have hBridge3 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt4 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge8 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge10 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge9.trans hBridge8
  have hInt11 : (4437238879871556268036528872648013025639971622699755872998455126355768649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36804253326991865186265018515453666476761423531430073432236527088969 : Int) * (33263351399006167568089 : Int) * (7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801 : Int) = (1224232811393772256043526926330862018088754404600146176388696276853193972326005109268310241 : Int) * 4437238879871556268036528872648013025639971622699755872998455126355768649 * 1643252379763443023417049 := rfl
  have hBridge15 : (q11EdgeS000G026082E2LogP3 * (q11EdgeS000G026082E2LogY ^ 2)) = N3.frac (1224232811393772256043526926330862018088754404600146176388696276853193972326005109268310241) (7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1224232811393772256043526926330862018088754404600146176388696276853193972326005109268310241 : Int) * 7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801 = (1224232811393772256043526926330862018088754404600146176388696276853193972326005109268310241 : Int) * 7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801 := rfl
  have hBridge19 : (q11EdgeS000G026082E2LogP3 * (q11EdgeS000G026082E2LogY ^ 2)) = q11EdgeS000G026082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 3 q11EdgeS000G026082E2LogP3 q11EdgeS000G026082E2LogP4 q11EdgeS000G026082E2LogP3_exact hBridge19
theorem q11EdgeS000G026082E2LogP5_exact : (q11EdgeS000G026082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082E2LogP5 := by
  have hBridge1 : q11EdgeS000G026082E2LogP5 = N3.frac (40722086199584288052173896575241556640334382608862310694419011124813011325406022203942640339550151347381343499449) (11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249) := rfl
  have hBridge2 : q11EdgeS000G026082E2LogP4 = N3.frac (1224232811393772256043526926330862018088754404600146176388696276853193972326005109268310241) (7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801) := rfl
  have hBridge3 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt4 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge8 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge10 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge9.trans hBridge8
  have hInt11 : (7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224232811393772256043526926330862018088754404600146176388696276853193972326005109268310241 : Int) * (33263351399006167568089 : Int) * (11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249 : Int) = (40722086199584288052173896575241556640334382608862310694419011124813011325406022203942640339550151347381343499449 : Int) * 7291503348927809117956208535476993980995418775540801870622174820028117575915893673872732886296801 * 1643252379763443023417049 := rfl
  have hBridge15 : (q11EdgeS000G026082E2LogP4 * (q11EdgeS000G026082E2LogY ^ 2)) = N3.frac (40722086199584288052173896575241556640334382608862310694419011124813011325406022203942640339550151347381343499449) (11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40722086199584288052173896575241556640334382608862310694419011124813011325406022203942640339550151347381343499449 : Int) * 11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249 = (40722086199584288052173896575241556640334382608862310694419011124813011325406022203942640339550151347381343499449 : Int) * 11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249 := rfl
  have hBridge19 : (q11EdgeS000G026082E2LogP4 * (q11EdgeS000G026082E2LogY ^ 2)) = q11EdgeS000G026082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 4 q11EdgeS000G026082E2LogP4 q11EdgeS000G026082E2LogP5 q11EdgeS000G026082E2LogP4_exact hBridge19
theorem q11EdgeS000G026082E2LogP6_exact : (q11EdgeS000G026082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082E2LogP6 := by
  have hBridge1 : q11EdgeS000G026082E2LogP6 = N3.frac (1354553062957391777438059630977398913526800671792503024624043210946779146007755585645283058631842823930123560916961679407032149241482961) (19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201) := rfl
  have hBridge2 : q11EdgeS000G026082E2LogP5 = N3.frac (40722086199584288052173896575241556640334382608862310694419011124813011325406022203942640339550151347381343499449) (11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249) := rfl
  have hBridge3 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hInt4 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge8 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge10 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge9.trans hBridge8
  have hInt11 : (11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40722086199584288052173896575241556640334382608862310694419011124813011325406022203942640339550151347381343499449 : Int) * (33263351399006167568089 : Int) * (19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201 : Int) = (1354553062957391777438059630977398913526800671792503024624043210946779146007755585645283058631842823930123560916961679407032149241482961 : Int) * 11981780230178736794300415875689121549816880536324781607397525628037464968293359797176986725684877596120473408166617560249 * 1643252379763443023417049 := rfl
  have hBridge15 : (q11EdgeS000G026082E2LogP5 * (q11EdgeS000G026082E2LogY ^ 2)) = N3.frac (1354553062957391777438059630977398913526800671792503024624043210946779146007755585645283058631842823930123560916961679407032149241482961) (19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1354553062957391777438059630977398913526800671792503024624043210946779146007755585645283058631842823930123560916961679407032149241482961 : Int) * 19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201 = (1354553062957391777438059630977398913526800671792503024624043210946779146007755585645283058631842823930123560916961679407032149241482961 : Int) * 19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201 := rfl
  have hBridge19 : (q11EdgeS000G026082E2LogP5 * (q11EdgeS000G026082E2LogY ^ 2)) = q11EdgeS000G026082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2LogY ^ 2) 5 q11EdgeS000G026082E2LogP5 q11EdgeS000G026082E2LogP6 q11EdgeS000G026082E2LogP5_exact hBridge19
def q11EdgeS000G026082E2LogPositive : QI := ⟨((-985682702083 : Rat) / 549755813888), ((-1971365404121 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082E2LogPositive_exact : logPos q11EdgeS000G026082E2LogArgument q11EdgeS000G026082E2LogK = q11EdgeS000G026082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082E2LogArgument q11EdgeS000G026082E2LogK q11EdgeS000G026082E2LogDown q11EdgeS000G026082E2LogUp q11EdgeS000G026082E2LogY q11EdgeS000G026082E2LogH0 q11EdgeS000G026082E2LogP6 q11EdgeS000G026082E2LogPositive
    q11EdgeS000G026082E2LogDown_exact q11EdgeS000G026082E2LogUp_exact q11EdgeS000G026082E2LogY_exact q11EdgeS000G026082E2LogH0_exact q11EdgeS000G026082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E2LogDown = N3.frac (732138245605) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G026082E2LogUp = N3.frac (1464276491211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082E2LogY = N3.frac (182382431717) (1281894059493) := rfl
  have hBridge7 : q11EdgeS000G026082E2LogH0 = N3.frac (4644494926063121570557420392573710570692723936992963013011858723544980048845350327359825829524262679343304627320459324703148) (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865) := rfl
  have hBridge8 : q11EdgeS000G026082E2LogP6 = N3.frac (1354553062957391777438059630977398913526800671792503024624043210946779146007755585645283058631842823930123560916961679407032149241482961) (19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732138245605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732138245604 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1281894059493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281894059492 rfl
  have hInt15 : (0 : Int) * 1281894059493 ≤ (182382431717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182382431717 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G026082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182382431717 : Int) * (4644494926063121570557420392573710570692723936992963013011858723544980048845350327359825829524262679343304627320459324703148 : Int) * (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 : Int) = (847074278712660233474058522376238102048686824827350487030141906158193103936664430772647031242221720710101722593403805464747821404945116 : Int) * 1281894059493 * 4612985388618813665805660112140311796679499006485040918848047366794424012792943521913139889388677874506382262144147760695865 := rfl
  have hBridge21 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0) = N3.frac (847074278712660233474058522376238102048686824827350487030141906158193103936664430772647031242221720710101722593403805464747821404945116) (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (847074278712660233474058522376238102048686824827350487030141906158193103936664430772647031242221720710101722593403805464747821404945116 : Int) * (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 : Int) = (1694148557425320466948117044752476204097373649654700974060283812316386207873328861545294062484443441420203445186807610929495642809890232 : Int) * 1 * 5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) = N3.frac (1694148557425320466948117044752476204097373649654700974060283812316386207873328861545294062484443441420203445186807610929495642809890232) (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25239326068312128184982468860448662611395793733617802381749955144147512731399170938679179791676335340772040026440061253520672188442271619810067142164884463093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182382431717 : Int) * (1354553062957391777438059630977398913526800671792503024624043210946779146007755585645283058631842823930123560916961679407032149241482961 : Int) * (25239326068312128184982468860448662611395793733617802381749955144147512731399170938679179791676335340772040026440061253520672188442271619810067142164884463093 : Int) = (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037 : Int) * 1281894059493 * 19689088877043783357295272140193367918776245260421410119322660777946113383049649534911919402978338536089368932903372141768627794654860879611285201 := rfl
  have hBridge31 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) = N3.frac (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037) (25239326068312128184982468860448662611395793733617802381749955144147512731399170938679179791676335340772040026440061253520672188442271619810067142164884463093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1281894059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182382431717 : Int) * (182382431717 : Int) * (1643252379763443023417049 : Int) = (33263351399006167568089 : Int) * 1281894059493 * 1281894059493 := rfl
  have hBridge36 : (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) = N3.frac (33263351399006167568089) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G026082E2LogY ^ 2) = (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogY) := pow_two q11EdgeS000G026082E2LogY
  have hBridge38 : (q11EdgeS000G026082E2LogY ^ 2) = N3.frac (33263351399006167568089) (1643252379763443023417049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1643252379763443023417049 - (33263351399006167568089 : Int) * 1) * (1643252379763443023417049 : Int) = (1609989028364436855848960 : Int) * 1 * 1643252379763443023417049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2)) = N3.frac (1609989028364436855848960) (1643252379763443023417049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25239326068312128184982468860448662611395793733617802381749955144147512731399170938679179791676335340772040026440061253520672188442271619810067142164884463093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1643252379763443023417049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24728421850297107862279658730340249589759422811147726367801772767067171895549351477870309647526587052336580817390906471090116804481699484229076838901318942720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1609989028364436855848960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037 : Int) * 1643252379763443023417049 * (24728421850297107862279658730340249589759422811147726367801772767067171895549351477870309647526587052336580817390906471090116804481699484229076838901318942720 : Int) = (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037 : Int) * 25239326068312128184982468860448662611395793733617802381749955144147512731399170938679179791676335340772040026440061253520672188442271619810067142164884463093 * (1609989028364436855848960 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))) = N3.frac (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037) (24728421850297107862279658730340249589759422811147726367801772767067171895549351477870309647526587052336580817390906471090116804481699484229076838901318942720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24728421850297107862279658730340249589759422811147726367801772767067171895549351477870309647526587052336580817390906471090116804481699484229076838901318942720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037 : Int) * (12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360 : Int) = (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037 : Int) * 1 * 24728421850297107862279658730340249589759422811147726367801772767067171895549351477870309647526587052336580817390906471090116804481699484229076838901318942720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2)))) = N3.frac (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037) (12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G026082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G026082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G026082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G026082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1464276491211 : Int) * 549755813888 - (732138245605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G026082E2LogUp - q11EdgeS000G026082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464276491210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732138245605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1464276491210 : Int) = (1 : Int) * 1099511627776 * (732138245605 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G026082E2LogUp - q11EdgeS000G026082E2LogDown) / q11EdgeS000G026082E2LogDown) = N3.frac (1) (1464276491210) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (317348080412146217565922287039366536401912592743062488386789417177362039326216677299335640476591200504986120489849966378989832324181810047606486099233593098240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1694148557425320466948117044752476204097373649654700974060283812316386207873328861545294062484443441420203445186807610929495642809890232 : Int) * 12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360 - (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037 : Int) * 5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445) * (317348080412146217565922287039366536401912592743062488386789417177362039326216677299335640476591200504986120489849966378989832324181810047606486099233593098240 : Int) = (90918686322799270333843091995314467989665463238775716804185139652661210089824711080392331201279312635935325673279268009024087780717712778475060532227187878341 : Int) * 5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 * 12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) = N3.frac (90918686322799270333843091995314467989665463238775716804185139652661210089824711080392331201279312635935325673279268009024087780717712778475060532227187878341) (317348080412146217565922287039366536401912592743062488386789417177362039326216677299335640476591200504986120489849966378989832324181810047606486099233593098240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G026082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (317348080412146217565922287039366536401912592743062488386789417177362039326216677299335640476591200504986120489849966378989832324181810047606486099233593098240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (30264671364988919979660252288757947578612574838930367315939847676979259426709811906751216933879013109682666825280186307810767395418339733849190339969024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((90918686322799270333843091995314467989665463238775716804185139652661210089824711080392331201279312635935325673279268009024087780717712778475060532227187878341 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 317348080412146217565922287039366536401912592743062488386789417177362039326216677299335640476591200504986120489849966378989832324181810047606486099233593098240) * (30264671364988919979660252288757947578612574838930367315939847676979259426709811906751216933879013109682666825280186307810767395418339733849190339969024000000000000000000000 : Int) = (-54262933278901157595193488728272822244338477771482724172075901122692533273618838560409437068683136246690939393495702144194046044279266900255871712525811508275391322113200971 : Int) * 317348080412146217565922287039366536401912592743062488386789417177362039326216677299335640476591200504986120489849966378989832324181810047606486099233593098240 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) + ((q11EdgeS000G026082E2LogK : Rat) * L2.hi)) = N3.frac (-54262933278901157595193488728272822244338477771482724172075901122692533273618838560409437068683136246690939393495702144194046044279266900255871712525811508275391322113200971) (30264671364988919979660252288757947578612574838930367315939847676979259426709811906751216933879013109682666825280186307810767395418339733849190339969024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1694148557425320466948117044752476204097373649654700974060283812316386207873328861545294062484443441420203445186807610929495642809890232 : Int) * 12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360 + (247046681511879707929014171843709675316571711172665910881010530516958374517839056251376182824058981277312213928310653401558686008658519478401474037 : Int) * 5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445) * (952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720 : Int) = (272756059006442999954358751007011586432927679715079193933145969233659251969085722916924208266549870062711060136543884972032103965993175980758593596355390636721 : Int) * 5913358566198465250413362283568129901856239419272569436440338216236453368155865336169911494546441274663097171557210071291247895389096445 * 12364210925148553931139829365170124794879711405573863183900886383533585947774675738935154823763293526168290408695453235545058402240849742114538419450659471360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) = N3.frac (272756059006442999954358751007011586432927679715079193933145969233659251969085722916924208266549870062711060136543884972032103965993175980758593596355390636721) (952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464276491210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((272756059006442999954358751007011586432927679715079193933145969233659251969085722916924208266549870062711060136543884972032103965993175980758593596355390636721 : Int) * 1464276491210 + (1 : Int) * 952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720) * (952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720 : Int) = (272756059007093180604633153804987083175054399615657811225928605210347902293409935228457225596455273346379321195817166399741756923412638078722753556067771122353 : Int) * 952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720 * 1464276491210 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) + ((q11EdgeS000G026082E2LogUp - q11EdgeS000G026082E2LogDown) / q11EdgeS000G026082E2LogDown)) = N3.frac (272756059007093180604633153804987083175054399615657811225928605210347902293409935228457225596455273346379321195817166399741756923412638078722753556067771122353) (952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G026082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (90794014094966759938980756866273842735837724516791101947819543030937778280129435720253650801637039329048000475840558923432302186255019201547571019907072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((272756059007093180604633153804987083175054399615657811225928605210347902293409935228457225596455273346379321195817166399741756923412638078722753556067771122353 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720) * (90794014094966759938980756866273842735837724516791101947819543030937778280129435720253650801637039329048000475840558923432302186255019201547571019907072000000000000000000000 : Int) = (-162788799833013194769875356536805066162703762011396704654957714393787530772984267342350014320887695565799578573604183003358660896503176463639502301664363485840114932479100447 : Int) * 952044241236438652697766861118099609205737778229187465160368251532086117978650031898006921429773601514958361469549899136969496972545430142819458297700779294720 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) + ((q11EdgeS000G026082E2LogUp - q11EdgeS000G026082E2LogDown) / q11EdgeS000G026082E2LogDown)) + ((q11EdgeS000G026082E2LogK : Rat) * L2.lo)) = N3.frac (-162788799833013194769875356536805066162703762011396704654957714393787530772984267342350014320887695565799578573604183003358660896503176463639502301664363485840114932479100447) (90794014094966759938980756866273842735837724516791101947819543030937778280129435720253650801637039329048000475840558923432302186255019201547571019907072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (30264671364988919979660252288757947578612574838930367315939847676979259426709811906751216933879013109682666825280186307810767395418339733849190339969024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1971365404166 : Int) * 30264671364988919979660252288757947578612574838930367315939847676979259426709811906751216933879013109682666825280186307810767395418339733849190339969024000000000000000000000 ≤ (-54262933278901157595193488728272822244338477771482724172075901122692533273618838560409437068683136246690939393495702144194046044279266900255871712525811508275391322113200971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7456353712867287293278927562118360044922907416598461439000822097462621416115214449114929754841107890172935466303715362499923840014647903810201801324776939929656237966229504 rfl
  have hInt114 : (-54262933278901157595193488728272822244338477771482724172075901122692533273618838560409437068683136246690939393495702144194046044279266900255871712525811508275391322113200971 : Int) * 1099511627776 < ((-1971365404166 : Int)+1) * 30264671364988919979660252288757947578612574838930367315939847676979259426709811906751216933879013109682666825280186307810767395418339733849190339969024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22808317652121632686381324726639587533689667422331905876939025579516638010594597457636287179037905219509731358976470945310843555403691830038988538644247060070343762033770495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) + ((q11EdgeS000G026082E2LogK : Rat) * L2.hi))) = N3.frac (-1971365404166) 1099511627776 := root129_rdn_cert (-1971365404166 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (90794014094966759938980756866273842735837724516791101947819543030937778280129435720253650801637039329048000475840558923432302186255019201547571019907072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1971365404121 : Int)-1) * 90794014094966759938980756866273842735837724516791101947819543030937778280129435720253650801637039329048000475840558923432302186255019201547571019907072000000000000000000000 < (-162788799833013194769875356536805066162703762011396704654957714393787530772984267342350014320887695565799578573604183003358660896503176463639502301664363485840114932479100447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84936028953976826052459946294818453827095267562101822352189005748575860299638745818929947230487239153124258584999937253643022118856658509117809838748487710979936418820784127 rfl
  have hInt118 : (-162788799833013194769875356536805066162703762011396704654957714393787530772984267342350014320887695565799578573604183003358660896503176463639502301664363485840114932479100447 : Int) * 1099511627776 ≤ (-1971365404121 : Int) * 90794014094966759938980756866273842735837724516791101947819543030937778280129435720253650801637039329048000475840558923432302186255019201547571019907072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5857985140989933886520810571455388908742456954689279595630537282361917980490689901323703571149800175923741890840621669789280067398360692429761181158584289020063581179215872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) + ((q11EdgeS000G026082E2LogUp - q11EdgeS000G026082E2LogDown) / q11EdgeS000G026082E2LogDown)) + ((q11EdgeS000G026082E2LogK : Rat) * L2.lo))) = N3.frac (-1971365404121) 1099511627776 := root129_rup_cert (-1971365404121 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G026082E2LogPositive.lo = N3.frac (-985682702083) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G026082E2LogPositive.hi = N3.frac (-1971365404121) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1971365404166 : Int) * 549755813888 = (-985682702083 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) + ((q11EdgeS000G026082E2LogK : Rat) * L2.hi))) = q11EdgeS000G026082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1971365404121 : Int) * 1099511627776 = (-1971365404121 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082E2LogY * q11EdgeS000G026082E2LogP6) / ((1 : Rat) - (q11EdgeS000G026082E2LogY ^ 2))))) + ((q11EdgeS000G026082E2LogUp - q11EdgeS000G026082E2LogDown) / q11EdgeS000G026082E2LogDown)) + ((q11EdgeS000G026082E2LogK : Rat) * L2.lo))) = q11EdgeS000G026082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G026082E2LogValue : QI := ⟨((-985682702083 : Rat) / 549755813888), ((-1971365404121 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082E2LogValue_exact : logI q11EdgeS000G026082E2LogArgument = q11EdgeS000G026082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082E2LogArgument q11EdgeS000G026082E2LogK q11EdgeS000G026082E2LogPositive q11EdgeS000G026082E2LogValue q11EdgeS000G026082E2LogK_exact q11EdgeS000G026082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E2LogArgument = N3.frac (6664262880256304608134231908164777280161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (6664262880256304608134231908164777280161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6664262880256304608134231908164777280160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082E2LogPositive.lo = N3.frac (-985682702083) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G026082E2LogPositive.hi = N3.frac (-1971365404121) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082E2LogValue.lo = N3.frac (-985682702083) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G026082E2LogValue.hi = N3.frac (-1971365404121) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-985682702083 : Int) * 549755813888 = (-985682702083 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G026082E2LogPositive.lo = q11EdgeS000G026082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1971365404121 : Int) * 1099511627776 = (-1971365404121 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082E2LogPositive.hi = q11EdgeS000G026082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082E2AtanMagnitude : Rat := ((81102294823008988369 : Rat) / 9310244610000000000)
def q11EdgeS000G026082E2AtanReduced : Rat := ((9310244610000000000 : Rat) / 81102294823008988369)
def q11EdgeS000G026082E2AtanRatio : Rat := ((9310244610000000000 : Rat) / 81102294823008988369)
def q11EdgeS000G026082E2AtanDown : Rat := ((31554970881 : Rat) / 274877906944)
def q11EdgeS000G026082E2AtanUp : Rat := ((126219883525 : Rat) / 1099511627776)
def q11EdgeS000G026082E2AtanIndex : Nat := 0
theorem q11EdgeS000G026082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082E2AtanArgument = q11EdgeS000G026082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082E2AtanArgument = N3.frac (81102294823008988369) (9310244610000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (0 : Int) * 9310244610000000000 ≤ (81102294823008988369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81102294823008988369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082E2AtanMagnitude = N3.frac (81102294823008988369) (9310244610000000000) := rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (81102294823008988369 : Int) * 9310244610000000000 = (81102294823008988369 : Int) * 9310244610000000000 := rfl
  have hBridge11 : q11EdgeS000G026082E2AtanArgument = q11EdgeS000G026082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082E2AtanMagnitude = q11EdgeS000G026082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G026082E2AtanMagnitude = N3.frac (81102294823008988369) (9310244610000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (1 : Int) * 9310244610000000000 < (81102294823008988369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71792050213008988368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9310244610000000000 * (81102294823008988369 : Int) = (9310244610000000000 : Int) * 1 * (81102294823008988369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082E2AtanMagnitude) = N3.frac (9310244610000000000) (81102294823008988369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082E2AtanReduced = N3.frac (9310244610000000000) (81102294823008988369) := rfl
  have hInt14 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9310244610000000000 : Int) * 81102294823008988369 = (9310244610000000000 : Int) * 81102294823008988369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082E2AtanMagnitude) = q11EdgeS000G026082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082E2AtanIndex_exact : atIdx q11EdgeS000G026082E2AtanReduced = q11EdgeS000G026082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G026082E2AtanReduced = N3.frac (9310244610000000000) (81102294823008988369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (81102294823008988369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81102294823008988368 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9310244610000000000 : Int) * 8 < (1 : Int) * 81102294823008988369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6620337943008988368 rfl
  have hBridge13 : q11EdgeS000G026082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082E2AtanIndex]
theorem q11EdgeS000G026082E2AtanRatio_exact : (q11EdgeS000G026082E2AtanReduced - (q11EdgeS000G026082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082E2AtanReduced * ((q11EdgeS000G026082E2AtanIndex : Rat) / 4)) = q11EdgeS000G026082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G026082E2AtanReduced = N3.frac (9310244610000000000) (81102294823008988369) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9310244610000000000 : Int) * 1 - (0 : Int) * 81102294823008988369) * (81102294823008988369 : Int) = (9310244610000000000 : Int) * 81102294823008988369 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082E2AtanReduced - ((q11EdgeS000G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (9310244610000000000) (81102294823008988369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9310244610000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 81102294823008988369 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082E2AtanReduced * ((q11EdgeS000G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082E2AtanReduced * ((q11EdgeS000G026082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9310244610000000000 : Int) * 1 * (81102294823008988369 : Int) = (9310244610000000000 : Int) * 81102294823008988369 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082E2AtanReduced - ((q11EdgeS000G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082E2AtanReduced * ((q11EdgeS000G026082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9310244610000000000) (81102294823008988369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082E2AtanRatio = N3.frac (9310244610000000000) (81102294823008988369) := rfl
  have hInt35 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (81102294823008988369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9310244610000000000 : Int) * 81102294823008988369 = (9310244610000000000 : Int) * 81102294823008988369 := rfl
  have hBridge38 : ((q11EdgeS000G026082E2AtanReduced - ((q11EdgeS000G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082E2AtanReduced * ((q11EdgeS000G026082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082E2AtanDown_exact : rdn q11EdgeS000G026082E2AtanRatio = q11EdgeS000G026082E2AtanDown := by
  have hBridge1 : q11EdgeS000G026082E2AtanRatio = N3.frac (9310244610000000000) (81102294823008988369) := rfl
  have hInt2 : 0 < (81102294823008988369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126219883524 : Int) * 81102294823008988369 ≤ (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44527580219749267644 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 < ((126219883524 : Int)+1) * 81102294823008988369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36574714603259720724 rfl
  have hBridge5 : (rdn q11EdgeS000G026082E2AtanRatio) = N3.frac (126219883524) 1099511627776 := root129_rdn_cert (126219883524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126219883524 : Int) * 274877906944 = (31554970881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082E2AtanRatio) = q11EdgeS000G026082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082E2AtanUp_exact : rup q11EdgeS000G026082E2AtanRatio = q11EdgeS000G026082E2AtanUp := by
  have hBridge1 : q11EdgeS000G026082E2AtanRatio = N3.frac (9310244610000000000) (81102294823008988369) := rfl
  have hInt2 : 0 < (81102294823008988369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126219883525 : Int)-1) * 81102294823008988369 < (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44527580219749267643 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 ≤ (126219883525 : Int) * 81102294823008988369 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36574714603259720725 rfl
  have hBridge5 : (rup q11EdgeS000G026082E2AtanRatio) = N3.frac (126219883525) 1099511627776 := root129_rup_cert (126219883525 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082E2AtanUp = N3.frac (126219883525) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126219883525 : Int) * 1099511627776 = (126219883525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082E2AtanRatio) = q11EdgeS000G026082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082E2AtanH0 : Rat := ((134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131 : Rat) / (55 * 2 ^ 380))
def q11EdgeS000G026082E2AtanH1 : Rat := ((1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327 : Rat) / (165 * 2 ^ 304))
def q11EdgeS000G026082E2AtanH2 : Rat := ((4700739272509306099254636249345084334536538134721859721312440768375291 : Rat) / (55 * 2 ^ 228))
def q11EdgeS000G026082E2AtanH3 : Rat := ((62162168359118321965899800261879073785661099015 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G026082E2AtanH4 : Rat := ((822175055299350736365047 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G026082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082E2AtanP1 : Rat := ((995716187300757916161 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G026082E2AtanP2 : Rat := ((991450725652758020070248520347507104977921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G026082E2AtanP3 : Rat := ((987203536443533956001652137421519849337134061771528389874081281 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G026082E2AtanP4 : Rat := ((982974541397380449922517925623457312450893523059103831101968353863975806257897482241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G026082E2AtanP5 : Rat := ((978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G026082E2AtanP6 : Rat := ((974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G026082E2AtanH6_exact : hsum (-q11EdgeS000G026082E2AtanDown ^ 2) 6 0 = q11EdgeS000G026082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge8 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (-995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082E2AtanH5_exact : hsum (-q11EdgeS000G026082E2AtanDown ^ 2) 5 1 = q11EdgeS000G026082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge8 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (-995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-995716187300757916161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH6)) = q11EdgeS000G026082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E2AtanDown ^ 2) 5 0 q11EdgeS000G026082E2AtanH6 q11EdgeS000G026082E2AtanH5 q11EdgeS000G026082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f9e9435746e90dee : q11EdgeS000G026082E2AtanH4 = N3.frac (822175055299350736365047) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanH4_exact : hsum (-q11EdgeS000G026082E2AtanDown ^ 2) 4 2 = q11EdgeS000G026082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge8 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (-995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E2AtanH4 = N3.frac (822175055299350736365047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f9e9435746e90dee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-995716187300757916161 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-995716187300757916161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH5) = N3.frac (-995716187300757916161) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-995716187300757916161 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822175055299350736365047 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH5)) = N3.frac (822175055299350736365047) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822175055299350736365047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822175055299350736365047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH5)) = q11EdgeS000G026082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E2AtanDown ^ 2) 4 1 q11EdgeS000G026082E2AtanH5 q11EdgeS000G026082E2AtanH4 q11EdgeS000G026082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7da812a8c29e2888 : q11EdgeS000G026082E2AtanH3 = N3.frac (62162168359118321965899800261879073785661099015) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanH3_exact : hsum (-q11EdgeS000G026082E2AtanDown ^ 2) 3 3 = q11EdgeS000G026082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge8 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (-995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E2AtanH3 = N3.frac (62162168359118321965899800261879073785661099015) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7da812a8c29e2888
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E2AtanH4 = N3.frac (822175055299350736365047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f9e9435746e90dee
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-995716187300757916161 : Int) * (822175055299350736365047 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-90961445706273257237826056271244602168536063 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH4) = N3.frac (-90961445706273257237826056271244602168536063) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-90961445706273257237826056271244602168536063 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62162168359118321965899800261879073785661099015 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH4)) = N3.frac (62162168359118321965899800261879073785661099015) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62162168359118321965899800261879073785661099015 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62162168359118321965899800261879073785661099015 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH4)) = q11EdgeS000G026082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E2AtanDown ^ 2) 3 2 q11EdgeS000G026082E2AtanH4 q11EdgeS000G026082E2AtanH3 q11EdgeS000G026082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3097c01af89ba5b5 : q11EdgeS000G026082E2AtanH2 = N3.frac (4700739272509306099254636249345084334536538134721859721312440768375291) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanH2_exact : hsum (-q11EdgeS000G026082E2AtanDown ^ 2) 2 4 = q11EdgeS000G026082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge8 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (-995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E2AtanH2 = N3.frac (4700739272509306099254636249345084334536538134721859721312440768375291) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3097c01af89ba5b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E2AtanH3 = N3.frac (62162168359118321965899800261879073785661099015) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7da812a8c29e2888
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-995716187300757916161 : Int) * (62162168359118321965899800261879073785661099015 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-8842268181841300921351681194074132804719856729056207072358927097345 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH3) = N3.frac (-8842268181841300921351681194074132804719856729056207072358927097345) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-8842268181841300921351681194074132804719856729056207072358927097345 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4700739272509306099254636249345084334536538134721859721312440768375291 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH3)) = N3.frac (4700739272509306099254636249345084334536538134721859721312440768375291) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4700739272509306099254636249345084334536538134721859721312440768375291 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4700739272509306099254636249345084334536538134721859721312440768375291 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH3)) = q11EdgeS000G026082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E2AtanDown ^ 2) 2 3 q11EdgeS000G026082E2AtanH3 q11EdgeS000G026082E2AtanH2 q11EdgeS000G026082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_26c1a0762134e3ff : q11EdgeS000G026082E2AtanH1 = N3.frac (1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanH1_exact : hsum (-q11EdgeS000G026082E2AtanDown ^ 2) 1 5 = q11EdgeS000G026082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge8 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (-995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E2AtanH1 = N3.frac (1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_26c1a0762134e3ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E2AtanH2 = N3.frac (4700739272509306099254636249345084334536538134721859721312440768375291) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3097c01af89ba5b5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-995716187300757916161 : Int) * (4700739272509306099254636249345084334536538134721859721312440768375291 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-4680602185917904739181743964161780454449234529129357080367962566666484825036711190761977851 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH2) = N3.frac (-4680602185917904739181743964161780454449234529129357080367962566666484825036711190761977851) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-4680602185917904739181743964161780454449234529129357080367962566666484825036711190761977851 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH2)) = N3.frac (1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH2)) = q11EdgeS000G026082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E2AtanDown ^ 2) 1 4 q11EdgeS000G026082E2AtanH2 q11EdgeS000G026082E2AtanH1 q11EdgeS000G026082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d734cfca947695a : q11EdgeS000G026082E2AtanH0 = N3.frac (134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanH0_exact : hsum (-q11EdgeS000G026082E2AtanDown ^ 2) 0 6 = q11EdgeS000G026082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge8 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (-995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E2AtanH0 = N3.frac (134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d734cfca947695a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E2AtanH1 = N3.frac (1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_26c1a0762134e3ff
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-995716187300757916161 : Int) * (1778549852616594041698686973907767440361944482838635829318699707731856089316626167869103757327 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-590310292723906646529518697945532173440760124910945556838439139608874118711545073584884363044122790672454651820549 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH1) = N3.frac (-590310292723906646529518697945532173440760124910945556838439139608874118711545073584884363044122790672454651820549) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-590310292723906646529518697945532173440760124910945556838439139608874118711545073584884363044122790672454651820549 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH1)) = N3.frac (134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082E2AtanDown ^ 2)) * q11EdgeS000G026082E2AtanH1)) = q11EdgeS000G026082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E2AtanDown ^ 2) 0 5 q11EdgeS000G026082E2AtanH1 q11EdgeS000G026082E2AtanH0 q11EdgeS000G026082E2AtanH1_exact hBridge33
theorem q11EdgeS000G026082E2AtanP0_exact : (q11EdgeS000G026082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bab5230ee0d568ee : q11EdgeS000G026082E2AtanP1 = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanP1_exact : (q11EdgeS000G026082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G026082E2AtanP1 = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bab5230ee0d568ee
  have hBridge2 : q11EdgeS000G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge10 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (995716187300757916161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E2AtanP0 * (q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (995716187300757916161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (995716187300757916161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E2AtanP0 * (q11EdgeS000G026082E2AtanDown ^ 2)) = q11EdgeS000G026082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2AtanDown ^ 2) 0 q11EdgeS000G026082E2AtanP0 q11EdgeS000G026082E2AtanP1 q11EdgeS000G026082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae8b583ee3bab862 : q11EdgeS000G026082E2AtanP2 = N3.frac (991450725652758020070248520347507104977921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanP2_exact : (q11EdgeS000G026082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G026082E2AtanP2 = N3.frac (991450725652758020070248520347507104977921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ae8b583ee3bab862
  have hBridge2 : q11EdgeS000G026082E2AtanP1 = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bab5230ee0d568ee
  have hBridge3 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge10 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (995716187300757916161 : Int) * (995716187300757916161 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (991450725652758020070248520347507104977921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E2AtanP1 * (q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (991450725652758020070248520347507104977921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (991450725652758020070248520347507104977921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (991450725652758020070248520347507104977921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E2AtanP1 * (q11EdgeS000G026082E2AtanDown ^ 2)) = q11EdgeS000G026082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2AtanDown ^ 2) 1 q11EdgeS000G026082E2AtanP1 q11EdgeS000G026082E2AtanP2 q11EdgeS000G026082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4f9d5a15cd78066 : q11EdgeS000G026082E2AtanP3 = N3.frac (987203536443533956001652137421519849337134061771528389874081281) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanP3_exact : (q11EdgeS000G026082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G026082E2AtanP3 = N3.frac (987203536443533956001652137421519849337134061771528389874081281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4f9d5a15cd78066
  have hBridge2 : q11EdgeS000G026082E2AtanP2 = N3.frac (991450725652758020070248520347507104977921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ae8b583ee3bab862
  have hBridge3 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge10 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (991450725652758020070248520347507104977921 : Int) * (995716187300757916161 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (987203536443533956001652137421519849337134061771528389874081281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E2AtanP2 * (q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (987203536443533956001652137421519849337134061771528389874081281) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (987203536443533956001652137421519849337134061771528389874081281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (987203536443533956001652137421519849337134061771528389874081281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E2AtanP2 * (q11EdgeS000G026082E2AtanDown ^ 2)) = q11EdgeS000G026082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2AtanDown ^ 2) 2 q11EdgeS000G026082E2AtanP2 q11EdgeS000G026082E2AtanP3 q11EdgeS000G026082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4540750c2f04bc5f : q11EdgeS000G026082E2AtanP4 = N3.frac (982974541397380449922517925623457312450893523059103831101968353863975806257897482241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanP4_exact : (q11EdgeS000G026082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G026082E2AtanP4 = N3.frac (982974541397380449922517925623457312450893523059103831101968353863975806257897482241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4540750c2f04bc5f
  have hBridge2 : q11EdgeS000G026082E2AtanP3 = N3.frac (987203536443533956001652137421519849337134061771528389874081281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4f9d5a15cd78066
  have hBridge3 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge10 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (987203536443533956001652137421519849337134061771528389874081281 : Int) * (995716187300757916161 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (982974541397380449922517925623457312450893523059103831101968353863975806257897482241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E2AtanP3 * (q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (982974541397380449922517925623457312450893523059103831101968353863975806257897482241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (982974541397380449922517925623457312450893523059103831101968353863975806257897482241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (982974541397380449922517925623457312450893523059103831101968353863975806257897482241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E2AtanP3 * (q11EdgeS000G026082E2AtanDown ^ 2)) = q11EdgeS000G026082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2AtanDown ^ 2) 3 q11EdgeS000G026082E2AtanP3 q11EdgeS000G026082E2AtanP4 q11EdgeS000G026082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be343b5067536d48 : q11EdgeS000G026082E2AtanP5 = N3.frac (978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanP5_exact : (q11EdgeS000G026082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G026082E2AtanP5 = N3.frac (978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_be343b5067536d48
  have hBridge2 : q11EdgeS000G026082E2AtanP4 = N3.frac (982974541397380449922517925623457312450893523059103831101968353863975806257897482241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4540750c2f04bc5f
  have hBridge3 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge10 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (982974541397380449922517925623457312450893523059103831101968353863975806257897482241 : Int) * (995716187300757916161 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E2AtanP4 * (q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E2AtanP4 * (q11EdgeS000G026082E2AtanDown ^ 2)) = q11EdgeS000G026082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2AtanDown ^ 2) 4 q11EdgeS000G026082E2AtanP4 q11EdgeS000G026082E2AtanP5 q11EdgeS000G026082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fcfe104e42763a2e : q11EdgeS000G026082E2AtanP6 = N3.frac (974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanP6_exact : (q11EdgeS000G026082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G026082E2AtanP6 = N3.frac (974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fcfe104e42763a2e
  have hBridge2 : q11EdgeS000G026082E2AtanP5 = N3.frac (978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_be343b5067536d48
  have hBridge3 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31554970881 : Int) * (31554970881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (995716187300757916161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E2AtanDown ^ 2) = (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanDown) := pow_two q11EdgeS000G026082E2AtanDown
  have hBridge10 : (q11EdgeS000G026082E2AtanDown ^ 2) = N3.frac (995716187300757916161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (978763662573910688095184767483755618131550731556475657979691807786464408880861235590553845174971664396801 : Int) * (995716187300757916161 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E2AtanP5 * (q11EdgeS000G026082E2AtanDown ^ 2)) = N3.frac (974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E2AtanP5 * (q11EdgeS000G026082E2AtanDown ^ 2)) = q11EdgeS000G026082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E2AtanDown ^ 2) 5 q11EdgeS000G026082E2AtanP5 q11EdgeS000G026082E2AtanP6 q11EdgeS000G026082E2AtanP5_exact hBridge19
def q11EdgeS000G026082E2AtanSeries : QI := ⟨((4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Rat) / (715 * 2 ^ 494)), ((4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G026082E2AtanShifted : QI := ⟨((4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Rat) / (715 * 2 ^ 494)), ((4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G026082E2AtanPositive : QI := ⟨((1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501 : Rat) / (13637542724609375 * 2 ^ 494)), ((1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS000G026082E2AtanValue : QI := ⟨((1601439049549 : Rat) / 1099511627776), ((1601439049551 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ce78a669b36ef80a : q11EdgeS000G026082E2AtanSeries.lo = N3.frac (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63319f5b77709d69 : q11EdgeS000G026082E2AtanSeries.hi = N3.frac (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanSeries_exact : atser q11EdgeS000G026082E2AtanRatio = q11EdgeS000G026082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082E2AtanRatio q11EdgeS000G026082E2AtanDown q11EdgeS000G026082E2AtanUp q11EdgeS000G026082E2AtanH0 q11EdgeS000G026082E2AtanP6 q11EdgeS000G026082E2AtanSeries
    q11EdgeS000G026082E2AtanDown_exact q11EdgeS000G026082E2AtanUp_exact q11EdgeS000G026082E2AtanH0_exact q11EdgeS000G026082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E2AtanDown = N3.frac (31554970881) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G026082E2AtanUp = N3.frac (126219883525) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082E2AtanH0 = N3.frac (134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d734cfca947695a
  have hBridge7 : q11EdgeS000G026082E2AtanP6 = N3.frac (974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fcfe104e42763a2e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (31554970881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31554970881 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (31554970881 : Int) * (134854086007382115645679681646298140281520843617314027364233819437485794470810116403151655888122774724600329064859131 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (4255316757146812210239596867802287958027843362738898840911235353225276044377564027581670958176646350187686178004647839071964411 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanH0) = N3.frac (4255316757146812210239596867802287958027843362738898840911235353225276044377564027581670958176646350187686178004647839071964411) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31554970881 : Int) * (974570822366619875598521193935440129612459409949896183712235573263568710788920076455135455267029796196916648933990703794600961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (30752553921250913680907178721294167083840022495763415746012619997744252807087083549978092993861803298353069399096176349363329529369616641 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanP6) = N3.frac (30752553921250913680907178721294167083840022495763415746012619997744252807087083549978092993861803298353069399096176349363329529369616641) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30752553921250913680907178721294167083840022495763415746012619997744252807087083549978092993861803298353069399096176349363329529369616641 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (30752553921250913680907178721294167083840022495763415746012619997744252807087083549978092993861803298353069399096176349363329529369616641 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanP6) / (13 : Rat)) = N3.frac (30752553921250913680907178721294167083840022495763415746012619997744252807087083549978092993861803298353069399096176349363329529369616641) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4255316757146812210239596867802287958027843362738898840911235353225276044377564027581670958176646350187686178004647839071964411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (30752553921250913680907178721294167083840022495763415746012619997744252807087083549978092993861803298353069399096176349363329529369616641 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanH0) - ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanP6) / (13 : Rat))) = N3.frac (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4255316757146812210239596867802287958027843362738898840911235353225276044377564027581670958176646350187686178004647839071964411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (30752553921250913680907178721294167083840022495763415746012619997744252807087083549978092993861803298353069399096176349363329529369616641 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (4179794367413971793828227885176756733129325623942499745390777231759244744064008348085589710887492668579194463634249484233519224240415906913648497710903 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanH0) + ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanP6) / (13 : Rat))) = N3.frac (4179794367413971793828227885176756733129325623942499745390777231759244744064008348085589710887492668579194463634249484233519224240415906913648497710903) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((126219883525 : Int) * 274877906944 - (31554970881 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G026082E2AtanUp - q11EdgeS000G026082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((4179794367413971793828227885176756733129325623942499745390777231759244744064008348085589710887492668579194463634249484233519224240415906913648497710903 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanH0) + ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G026082E2AtanUp - q11EdgeS000G026082E2AtanDown)) = N3.frac (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082E2AtanSeries.lo = N3.frac (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce78a669b36ef80a
  have hBridge52 : q11EdgeS000G026082E2AtanSeries.hi = N3.frac (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63319f5b77709d69
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanH0) - ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanP6) / (13 : Rat))) = q11EdgeS000G026082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanH0) + ((q11EdgeS000G026082E2AtanDown * q11EdgeS000G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G026082E2AtanUp - q11EdgeS000G026082E2AtanDown)) = q11EdgeS000G026082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_12c1f0215c423a4a : q11EdgeS000G026082E2AtanShifted.lo = N3.frac (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4caa7914724da4a7 : q11EdgeS000G026082E2AtanShifted.hi = N3.frac (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanShifted_exact : atanS q11EdgeS000G026082E2AtanReduced = q11EdgeS000G026082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082E2AtanReduced q11EdgeS000G026082E2AtanRatio q11EdgeS000G026082E2AtanIndex q11EdgeS000G026082E2AtanSeries q11EdgeS000G026082E2AtanShifted
    q11EdgeS000G026082E2AtanIndex_exact q11EdgeS000G026082E2AtanRatio_exact q11EdgeS000G026082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E2AtanSeries.lo = N3.frac (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce78a669b36ef80a
  have hBridge5 : q11EdgeS000G026082E2AtanSeries.hi = N3.frac (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63319f5b77709d69
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082E2AtanSeries.lo) = N3.frac (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082E2AtanSeries.hi) = N3.frac (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082E2AtanShifted.lo = N3.frac (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12c1f0215c423a4a
  have hBridge17 : q11EdgeS000G026082E2AtanShifted.hi = N3.frac (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4caa7914724da4a7
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082E2AtanSeries.lo) = q11EdgeS000G026082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082E2AtanSeries.hi) = q11EdgeS000G026082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_935084cf02076b5f : q11EdgeS000G026082E2AtanPositive.lo = N3.frac (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d5e3ce527c1eef4 : q11EdgeS000G026082E2AtanPositive.hi = N3.frac (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E2AtanPositive_exact : atanP q11EdgeS000G026082E2AtanMagnitude = q11EdgeS000G026082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082E2AtanMagnitude q11EdgeS000G026082E2AtanReduced q11EdgeS000G026082E2AtanShifted q11EdgeS000G026082E2AtanPositive
    q11EdgeS000G026082E2AtanReduced_exact q11EdgeS000G026082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E2AtanMagnitude = N3.frac (81102294823008988369) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (1 : Int) * 9310244610000000000 < (81102294823008988369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71792050213008988368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082E2AtanShifted.lo = N3.frac (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12c1f0215c423a4a
  have hBridge24 : q11EdgeS000G026082E2AtanShifted.hi = N3.frac (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4caa7914724da4a7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (4179794367447231933851994856488293790578280711434522374055828906197725735578514401909658799858899171059856284394309977222221964542654450284173904369463 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082E2AtanShifted.hi) = N3.frac (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (4179794367410589012896890284671856943469983265563277342916243256027183355864256480276810131696995078349869665271430646599618644841985940665417839880393 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082E2AtanShifted.lo) = N3.frac (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082E2AtanPositive.lo = N3.frac (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_935084cf02076b5f
  have hBridge46 : q11EdgeS000G026082E2AtanPositive.hi = N3.frac (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d5e3ce527c1eef4
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082E2AtanShifted.hi) = q11EdgeS000G026082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082E2AtanShifted.lo) = q11EdgeS000G026082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082E2AtanValue_exact : atanI q11EdgeS000G026082E2AtanArgument = q11EdgeS000G026082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082E2AtanArgument q11EdgeS000G026082E2AtanMagnitude q11EdgeS000G026082E2AtanPositive q11EdgeS000G026082E2AtanValue
    q11EdgeS000G026082E2AtanMagnitude_exact q11EdgeS000G026082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E2AtanArgument = N3.frac (81102294823008988369) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (0 : Int) * 9310244610000000000 ≤ (81102294823008988369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81102294823008988369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082E2AtanPositive.lo = N3.frac (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_935084cf02076b5f
  have hBridge10 : q11EdgeS000G026082E2AtanPositive.hi = N3.frac (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d5e3ce527c1eef4
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1601439049549 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336531840184628495671172996969488902903943523316367638001148621088300201959711103432952524608482532311684880149350887784759975284622725346528541080815634576127819776 rfl
  have hInt13 : (1015931835699922178200494878903708685038972943126281440100427284680363400474400967158903750143201540657231863156673799979981416717225304721486230394993862582742454501 : Int) * 1099511627776 < ((1601439049549 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 360983851526601018528152634062421693536758874185336853518944262077993795932830277312678370294766454994338949773088404518441681781218250901595670119184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS000G026082E2AtanPositive.lo) = N3.frac (1601439049549) 1099511627776 := root129_rdn_cert (1601439049549 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1601439049551 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 407473901976426679375271804284351507987845713718205025435013170976099065653312736619090983419908176949241770284798678091856991602890541136442335285495658191867871231 rfl
  have hInt17 : (1015931835700621086455842209479735323010442163556512042413143523454877202086097232387129336880747440247231429891681975508525911929243440468638302532424774922479169307 : Int) * 1099511627776 ≤ (1601439049551 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 290041789734802834824053826747559088452856683783499466085079712190194932239228644126539911483340810356782059637640614211344665462950435111681875914504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS000G026082E2AtanPositive.hi) = N3.frac (1601439049551) 1099511627776 := root129_rup_cert (1601439049551 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082E2AtanValue.lo = N3.frac (1601439049549) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082E2AtanValue.hi = N3.frac (1601439049551) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601439049549 : Int) * 1099511627776 = (1601439049549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082E2AtanPositive.lo) = q11EdgeS000G026082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601439049551 : Int) * 1099511627776 = (1601439049551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082E2AtanPositive.hi) = q11EdgeS000G026082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082E2 : EV := ⟨⟨((-385351401527 : Rat) / 549755813888), ((-192675700761 : Rat) / 274877906944)⟩, ⟨((-985682702083 : Rat) / 1099511627776), ((-1971365404121 : Rat) / 2199023255552)⟩, ⟨((1601439049549 : Rat) / 1099511627776), ((1601439049551 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082E2AtU_exact : edge q11EdgeS000G026082E2U q11EdgeS000G026082Y = q11EdgeS000G026082E2 := by
  refine q11Edge082_exact q11EdgeS000G026082E2U q11EdgeS000G026082Y q11EdgeS000G026082E2LogArgument q11EdgeS000G026082E2AtanArgument q11EdgeS000G026082E2LogValue q11EdgeS000G026082E2AtanValue q11EdgeS000G026082E2
    q11EdgeS000G026082E2LogArgument_exact q11EdgeS000G026082E2AtanArgument_exact q11EdgeS000G026082E2LogValue_exact q11EdgeS000G026082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E2U = N3.frac (81102294823008988369) (200082645882704405000) := rfl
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
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (81102294823008988369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81102294823008988369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082E2LogValue.lo = N3.frac (-985682702083) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G026082E2LogValue.hi = N3.frac (-1971365404121) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-985682702083 : Int) * (1099511627776 : Int) = (-985682702083 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.lo) = N3.frac (-985682702083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1971365404121 : Int) * (2199023255552 : Int) = (-1971365404121 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.hi) = N3.frac (-1971365404121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082E2AtanValue.lo = N3.frac (1601439049549) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082E2AtanValue.hi = N3.frac (1601439049551) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-985682702083 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2085194329859 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2085194329859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81102294823008988369 : Int) * (-2085194329859 : Int) * (219993195664221304706595553280000 : Int) = (-169114045303491272516030480409971 : Int) * 200082645882704405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.lo) - (1 : Rat))) = N3.frac (-169114045303491272516030480409971) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1601439049549 : Int) * (343739368225345788604055552 : Int) = (23296545748917344032640625 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082E2AtanValue.lo) = N3.frac (23296545748917344032640625) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169114045303491272516030480409971 : Int) * 343739368225345788604055552 + (23296545748917344032640625 : Int) * 219993195664221304706595553280000) * (219993195664221304706595553280000 : Int) = (-154204256024184172335140480409971 : Int) * 219993195664221304706595553280000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E2AtanValue.lo)) = N3.frac (-154204256024184172335140480409971) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1971365404121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4170388659673 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4170388659673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (81102294823008988369 : Int) * (-4170388659673 : Int) * (439986391328442609413191106560000 : Int) = (-338228090603332941765025556343337 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.hi) - (1 : Rat))) = N3.frac (-338228090603332941765025556343337) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1601439049551 : Int) * (343739368225345788604055552 : Int) = (23296545748946438547046875 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082E2AtanValue.hi) = N3.frac (23296545748946438547046875) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-338228090603332941765025556343337 : Int) * 343739368225345788604055552 + (23296545748946438547046875 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (-308408512044681500424805556343337 : Int) * 439986391328442609413191106560000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E2AtanValue.hi)) = N3.frac (-308408512044681500424805556343337) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219993195664221304706595553280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-770702803054 : Int) * 219993195664221304706595553280000 ≤ (-154204256024184172335140480409971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84645568932619333190149686165504 rfl
  have hInt80 : (-154204256024184172335140480409971 : Int) * 1099511627776 < ((-770702803054 : Int)+1) * 219993195664221304706595553280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135347626731601971516445867114495 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E2AtanValue.lo))) = N3.frac (-770702803054) 1099511627776 := root129_rdn_cert (-770702803054 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-770702803044 : Int)-1) * 439986391328442609413191106560000 < (-308408512044681500424805556343337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263141733608495680705540273471487 rfl
  have hInt84 : (-308408512044681500424805556343337 : Int) * 1099511627776 ≤ (-770702803044 : Int) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176844657719946928707650833088512 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E2AtanValue.hi))) = N3.frac (-770702803044) 1099511627776 := root129_rup_cert (-770702803044 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082E2.g.lo = N3.frac (-385351401527) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-770702803054 : Int) * 549755813888 = (-385351401527 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E2AtanValue.lo))) = q11EdgeS000G026082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082E2.g.hi = N3.frac (-192675700761) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-770702803044 : Int) * 274877906944 = (-192675700761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E2AtanValue.hi))) = q11EdgeS000G026082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082E2.l.lo = N3.frac (-985682702083) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-985682702083 : Int) * 1099511627776 = (-985682702083 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.lo) = q11EdgeS000G026082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082E2.l.hi = N3.frac (-1971365404121) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1971365404121 : Int) * 2199023255552 = (-1971365404121 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E2LogValue.hi) = q11EdgeS000G026082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082E2.a.lo = N3.frac (1601439049549) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1601439049549 : Int) * 1099511627776 = (1601439049549 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082E2AtanValue.lo = q11EdgeS000G026082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082E2.a.hi = N3.frac (1601439049551) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1601439049551 : Int) * 1099511627776 = (1601439049551 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082E2AtanValue.hi = q11EdgeS000G026082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082E2_exact : edge (q11EdgeS000G026082X - 2) q11EdgeS000G026082Y = q11EdgeS000G026082E2 := by
  rw [q11EdgeS000G026082E2U_exact]
  exact q11EdgeS000G026082E2AtU_exact

end Li2Lean.P0.Q11Data
end
