/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G016.Coordinates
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
def q11EdgeS003G016082F03U : Rat := ((465519799941017302389 : Rat) / 79343669753721805000)
def q11EdgeS003G016082F03LogArgument : Rat := ((217207967422710125750351625517470665107321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082F03AtanArgument : Rat := ((465519799941017302389 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082F03U_exact : q11EdgeS003G016082X + frequencyEdge 3 = q11EdgeS003G016082F03U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 2 + (7 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (465519799941017302389 : Int) * 79343669753721805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G016082X + frequencyEdge 3) = N3.frac (465519799941017302389) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082F03U = N3.frac (465519799941017302389) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (465519799941017302389 : Int) * 79343669753721805000 = (465519799941017302389 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X + frequencyEdge 3) = q11EdgeS003G016082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082F03LogArgument_exact : q11EdgeS003G016082F03U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082F03LogArgument := by
  have hBridge1 : q11EdgeS003G016082F03U = N3.frac (465519799941017302389) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (465519799941017302389 : Int) * (465519799941017302389 : Int) * (6295417929987668396101649332458025000000 : Int) = (216708684137124772812812563017470665107321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082F03U * q11EdgeS003G016082F03U) = N3.frac (216708684137124772812812563017470665107321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03U ^ 2) = (q11EdgeS003G016082F03U * q11EdgeS003G016082F03U) := pow_two q11EdgeS003G016082F03U
  have hBridge8 : (q11EdgeS003G016082F03U ^ 2) = N3.frac (216708684137124772812812563017470665107321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt10 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4468929561250000 : Int) * (4468929561250000 : Int) * (251816717199506735844065973298321 : Int) = (19971331423414117501562500000000 : Int) * 15868733950744361 * 15868733950744361 := rfl
  have hBridge14 : (q11EdgeS003G016082Y * q11EdgeS003G016082Y) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G016082Y ^ 2) = (q11EdgeS003G016082Y * q11EdgeS003G016082Y) := pow_two q11EdgeS003G016082Y
  have hBridge16 : (q11EdgeS003G016082Y ^ 2) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := hBridge15.trans hBridge14
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((216708684137124772812812563017470665107321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (217207967422710125750351625517470665107321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082F03U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (217207967422710125750351625517470665107321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082F03LogArgument = N3.frac (217207967422710125750351625517470665107321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217207967422710125750351625517470665107321 : Int) * 6295417929987668396101649332458025000000 = (217207967422710125750351625517470665107321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082F03U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082F03AtanArgument_exact : q11EdgeS003G016082F03U / q11EdgeS003G016082Y = q11EdgeS003G016082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G016082F03U = N3.frac (465519799941017302389) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (465519799941017302389 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (465519799941017302389 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082F03U / q11EdgeS003G016082Y) = N3.frac (465519799941017302389) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082F03AtanArgument = N3.frac (465519799941017302389) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (465519799941017302389 : Int) * 22344647806250000000 = (465519799941017302389 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082F03U / q11EdgeS003G016082Y) = q11EdgeS003G016082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082F03LogK : Int := 5
def q11EdgeS003G016082F03LogDown : Rat := ((592749283295 : Rat) / 549755813888)
def q11EdgeS003G016082F03LogUp : Rat := ((1185498566591 : Rat) / 1099511627776)
def q11EdgeS003G016082F03LogY : Rat := ((42993469407 : Rat) / 1142505097183)
theorem q11EdgeS003G016082F03LogK_exact : logRed q11EdgeS003G016082F03LogArgument = q11EdgeS003G016082F03LogK := by
  have hBridge1 : q11EdgeS003G016082F03LogArgument = N3.frac (217207967422710125750351625517470665107321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2559925574498942354076567624081524867081 : Int) * 217207967422710125750351625517470665107321 + (-88323958309693658409071508141775730169565 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082F03LogArgument.num = (217207967422710125750351625517470665107321 : Int) ∧ q11EdgeS003G016082F03LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (2559925574498942354076567624081524867081) (-88323958309693658409071508141775730169565) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 217207967422710125750351625517470665107321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (217207967422710125750351625517470665107321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 217207967422710125750351625517470665107321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201453373759605388675252778638656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217207967422710125750351625517470665107321 : Int) * 1 * (201453373759605388675252778638656800000000 : Int) = (217207967422710125750351625517470665107321 : Int) * 6295417929987668396101649332458025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082F03LogArgument / pow2z (5 : Int)) = N3.frac (217207967422710125750351625517470665107321) (201453373759605388675252778638656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201453373759605388675252778638656800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201453373759605388675252778638656799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (217207967422710125750351625517470665107321 : Int) * 3 ≤ (4 : Int) * 201453373759605388675252778638656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154189592770291177449956238002215204678037 rfl
  have hBridge42 : (q11EdgeS003G016082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201453373759605388675252778638656800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201453373759605388675252778638656799999999 rfl
  have hInt45 : (2 : Int) * 201453373759605388675252778638656800000000 ≤ (217207967422710125750351625517470665107321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248717154748919599900549319275098395321963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G016082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 217207967422710125750351625517470665107321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G016082F03LogDown_exact : rdn (q11EdgeS003G016082F03LogArgument / pow2z q11EdgeS003G016082F03LogK) = q11EdgeS003G016082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogArgument = N3.frac (217207967422710125750351625517470665107321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201453373759605388675252778638656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217207967422710125750351625517470665107321 : Int) * 1 * (201453373759605388675252778638656800000000 : Int) = (217207967422710125750351625517470665107321 : Int) * 6295417929987668396101649332458025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F03LogArgument / pow2z q11EdgeS003G016082F03LogK) = N3.frac (217207967422710125750351625517470665107321) (201453373759605388675252778638656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201453373759605388675252778638656800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1185498566590 : Int) * 201453373759605388675252778638656800000000 ≤ (217207967422710125750351625517470665107321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128682314614781095039541355523566444548096 rfl
  have hInt18 : (217207967422710125750351625517470665107321 : Int) * 1099511627776 < ((1185498566590 : Int)+1) * 201453373759605388675252778638656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72771059144824293635711423115090355451903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082F03LogArgument / pow2z q11EdgeS003G016082F03LogK)) = N3.frac (1185498566590) 1099511627776 := root129_rdn_cert (1185498566590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F03LogDown = N3.frac (592749283295) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1185498566590 : Int) * 549755813888 = (592749283295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082F03LogArgument / pow2z q11EdgeS003G016082F03LogK)) = q11EdgeS003G016082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F03LogUp_exact : rup (q11EdgeS003G016082F03LogArgument / pow2z q11EdgeS003G016082F03LogK) = q11EdgeS003G016082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogArgument = N3.frac (217207967422710125750351625517470665107321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201453373759605388675252778638656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217207967422710125750351625517470665107321 : Int) * 1 * (201453373759605388675252778638656800000000 : Int) = (217207967422710125750351625517470665107321 : Int) * 6295417929987668396101649332458025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F03LogArgument / pow2z q11EdgeS003G016082F03LogK) = N3.frac (217207967422710125750351625517470665107321) (201453373759605388675252778638656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201453373759605388675252778638656800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1185498566591 : Int)-1) * 201453373759605388675252778638656800000000 < (217207967422710125750351625517470665107321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128682314614781095039541355523566444548095 rfl
  have hInt18 : (217207967422710125750351625517470665107321 : Int) * 1099511627776 ≤ (1185498566591 : Int) * 201453373759605388675252778638656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72771059144824293635711423115090355451904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082F03LogArgument / pow2z q11EdgeS003G016082F03LogK)) = N3.frac (1185498566591) 1099511627776 := root129_rup_cert (1185498566591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F03LogUp = N3.frac (1185498566591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1185498566591 : Int) * 1099511627776 = (1185498566591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082F03LogArgument / pow2z q11EdgeS003G016082F03LogK)) = q11EdgeS003G016082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F03LogY_exact : logCoordinate q11EdgeS003G016082F03LogDown = q11EdgeS003G016082F03LogY := by
  have hBridge1 : q11EdgeS003G016082F03LogDown = N3.frac (592749283295) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((592749283295 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (42993469407 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082F03LogDown - (1 : Rat)) = N3.frac (42993469407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((592749283295 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1142505097183 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082F03LogDown + (1 : Rat)) = N3.frac (1142505097183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42993469407 : Int) * 549755813888 * (1142505097183 : Int) = (42993469407 : Int) * 549755813888 * (1142505097183 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082F03LogDown - (1 : Rat)) / (q11EdgeS003G016082F03LogDown + (1 : Rat))) = N3.frac (42993469407) (1142505097183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082F03LogDown = ((q11EdgeS003G016082F03LogDown - (1 : Rat)) / (q11EdgeS003G016082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082F03LogDown = N3.frac (42993469407) (1142505097183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt23 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42993469407 : Int) * 1142505097183 = (42993469407 : Int) * 1142505097183 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082F03LogDown = q11EdgeS003G016082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082F03LogH0 : Rat := ((208520749618561621528900411693657609589177289146421469851142892474715819019887709688811924955219012567432443081559552890004 : Rat) / 208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695)
def q11EdgeS003G016082F03LogH1 : Rat := ((159807469576721582140737718833391961595071357256399387289452322295605287140306561058063481530272023 : Rat) / 479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765)
def q11EdgeS003G016082F03LogH2 : Rat := ((24489567115894316101378268462810332407745021828970293286306791437870045344 : Rat) / 122323969941088559600233651539622443753591644644643219818724595004372434295)
def q11EdgeS003G016082F03LogH3 : Rat := ((18763069696368562243664752796375136932221041945271 : Rat) / 131196820559512781754765975824112568985189476122317)
def q11EdgeS003G016082F03LogH4 : Rat := ((14375132813685354824275220 : Rat) / 129226471811824491179013411)
def q11EdgeS003G016082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F03LogP1 : Rat := ((1848438411650644931649 : Rat) / 1305317897089136274535489)
def q11EdgeS003G016082F03LogP2 : Rat := ((3416724561665559088588301166558531881859201 : Rat) / 1703854812461204957854103582131332064742720469121)
def q11EdgeS003G016082F03LogP3 : Rat := ((6315604921812832074025114820294804958613164162999678177686752449 : Rat) / 2224072180747064720004248209811317159156211720811694905794992636443135169)
def q11EdgeS003G016082F03LogP4 : Rat := ((11674006730288706890995815726493465569813928219463918594941218255309912463112388358401 : Rat) / 2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641)
def q11EdgeS003G016082F03LogP5 : Rat := ((21578682458133796247935717502256959916659407227770663123467791695876475974763468277491576098067961959933249 : Rat) / 3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449)
def q11EdgeS003G016082F03LogP6 : Rat := ((39886865528426468734979998853851771473642359812511712368484801374621014678887980909442403454949010070728171678004839872207497601 : Rat) / 4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561)
theorem q11EdgeS003G016082F03LogH6_exact : hsum (q11EdgeS003G016082F03LogY ^ 2) 6 0 = q11EdgeS003G016082F03LogH6 := by
  have hBridge1 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt2 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge6 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge8 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082F03LogH5_exact : hsum (q11EdgeS003G016082F03LogY ^ 2) 5 1 = q11EdgeS003G016082F03LogH5 := by
  have hBridge1 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt2 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge6 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge8 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1848438411650644931649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1305317897089136274535489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH6)) = q11EdgeS003G016082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 5 0 q11EdgeS003G016082F03LogH6 q11EdgeS003G016082F03LogH5 q11EdgeS003G016082F03LogH6_exact hBridge32
theorem q11EdgeS003G016082F03LogH4_exact : hsum (q11EdgeS003G016082F03LogY ^ 2) 4 2 = q11EdgeS003G016082F03LogH4 := by
  have hBridge1 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt2 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge6 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge8 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogH4 = N3.frac (14375132813685354824275220) (129226471811824491179013411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14358496867980499019890379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1848438411650644931649 : Int) * (1 : Int) * (14358496867980499019890379 : Int) = (1848438411650644931649 : Int) * 1305317897089136274535489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH5) = N3.frac (1848438411650644931649) (14358496867980499019890379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14358496867980499019890379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129226471811824491179013411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14358496867980499019890379 + (1848438411650644931649 : Int) * 9) * (129226471811824491179013411 : Int) = (14375132813685354824275220 : Int) * 9 * 14358496867980499019890379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH5)) = N3.frac (14375132813685354824275220) (129226471811824491179013411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129226471811824491179013411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129226471811824491179013411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14375132813685354824275220 : Int) * 129226471811824491179013411 = (14375132813685354824275220 : Int) * 129226471811824491179013411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH5)) = q11EdgeS003G016082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 4 1 q11EdgeS003G016082F03LogH5 q11EdgeS003G016082F03LogH4 q11EdgeS003G016082F03LogH5_exact hBridge32
theorem q11EdgeS003G016082F03LogH3_exact : hsum (q11EdgeS003G016082F03LogY ^ 2) 3 3 = q11EdgeS003G016082F03LogH3 := by
  have hBridge1 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt2 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge6 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge8 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogH3 = N3.frac (18763069696368562243664752796375136932221041945271) (131196820559512781754765975824112568985189476122317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F03LogH4 = N3.frac (14375132813685354824275220) (129226471811824491179013411) := rfl
  have hInt19 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129226471811824491179013411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18742402937073254536395139403444652712169925160331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1848438411650644931649 : Int) * (14375132813685354824275220 : Int) * (18742402937073254536395139403444652712169925160331 : Int) = (2952394185043958181373341847212031435873826420 : Int) * 1305317897089136274535489 * 129226471811824491179013411 := rfl
  have hBridge23 : ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH4) = N3.frac (2952394185043958181373341847212031435873826420) (18742402937073254536395139403444652712169925160331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18742402937073254536395139403444652712169925160331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131196820559512781754765975824112568985189476122317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18742402937073254536395139403444652712169925160331 + (2952394185043958181373341847212031435873826420 : Int) * 7) * (131196820559512781754765975824112568985189476122317 : Int) = (18763069696368562243664752796375136932221041945271 : Int) * 7 * 18742402937073254536395139403444652712169925160331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH4)) = N3.frac (18763069696368562243664752796375136932221041945271) (131196820559512781754765975824112568985189476122317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131196820559512781754765975824112568985189476122317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131196820559512781754765975824112568985189476122317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18763069696368562243664752796375136932221041945271 : Int) * 131196820559512781754765975824112568985189476122317 = (18763069696368562243664752796375136932221041945271 : Int) * 131196820559512781754765975824112568985189476122317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH4)) = q11EdgeS003G016082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 3 2 q11EdgeS003G016082F03LogH4 q11EdgeS003G016082F03LogH3 q11EdgeS003G016082F03LogH4_exact hBridge32
theorem q11EdgeS003G016082F03LogH2_exact : hsum (q11EdgeS003G016082F03LogY ^ 2) 2 4 = q11EdgeS003G016082F03LogH2 := by
  have hBridge1 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt2 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge6 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge8 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogH2 = N3.frac (24489567115894316101378268462810332407745021828970293286306791437870045344) (122323969941088559600233651539622443753591644644643219818724595004372434295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F03LogH3 = N3.frac (18763069696368562243664752796375136932221041945271) (131196820559512781754765975824112568985189476122317) := rfl
  have hInt19 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131196820559512781754765975824112568985189476122317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24464793988217711920046730307924488750718328928928643963744919000874486859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1848438411650644931649 : Int) * (18763069696368562243664752796375136932221041945271 : Int) * (24464793988217711920046730307924488750718328928928643963744919000874486859 : Int) = (4954625535320836266307630977168731405338580008329864512374487399111697 : Int) * 1305317897089136274535489 * 131196820559512781754765975824112568985189476122317 := rfl
  have hBridge23 : ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH3) = N3.frac (4954625535320836266307630977168731405338580008329864512374487399111697) (24464793988217711920046730307924488750718328928928643963744919000874486859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24464793988217711920046730307924488750718328928928643963744919000874486859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122323969941088559600233651539622443753591644644643219818724595004372434295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24464793988217711920046730307924488750718328928928643963744919000874486859 + (4954625535320836266307630977168731405338580008329864512374487399111697 : Int) * 5) * (122323969941088559600233651539622443753591644644643219818724595004372434295 : Int) = (24489567115894316101378268462810332407745021828970293286306791437870045344 : Int) * 5 * 24464793988217711920046730307924488750718328928928643963744919000874486859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH3)) = N3.frac (24489567115894316101378268462810332407745021828970293286306791437870045344) (122323969941088559600233651539622443753591644644643219818724595004372434295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122323969941088559600233651539622443753591644644643219818724595004372434295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122323969941088559600233651539622443753591644644643219818724595004372434295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24489567115894316101378268462810332407745021828970293286306791437870045344 : Int) * 122323969941088559600233651539622443753591644644643219818724595004372434295 = (24489567115894316101378268462810332407745021828970293286306791437870045344 : Int) * 122323969941088559600233651539622443753591644644643219818724595004372434295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH3)) = q11EdgeS003G016082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 2 3 q11EdgeS003G016082F03LogH3 q11EdgeS003G016082F03LogH2 q11EdgeS003G016082F03LogH3_exact hBridge32
theorem q11EdgeS003G016082F03LogH1_exact : hsum (q11EdgeS003G016082F03LogY ^ 2) 1 5 = q11EdgeS003G016082F03LogH1 := by
  have hBridge1 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt2 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge6 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge8 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogH1 = N3.frac (159807469576721582140737718833391961595071357256399387289452322295605287140306561058063481530272023) (479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F03LogH2 = N3.frac (24489567115894316101378268462810332407745021828970293286306791437870045344) (122323969941088559600233651539622443753591644644643219818724595004372434295) := rfl
  have hInt19 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122323969941088559600233651539622443753591644644643219818724595004372434295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159671667207096435475075924782906109373864857616587616113408896446403550707077864770662507298195255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1848438411650644931649 : Int) * (24489567115894316101378268462810332407745021828970293286306791437870045344 : Int) * (159671667207096435475075924782906109373864857616587616113408896446403550707077864770662507298195255 : Int) = (45267456541715555220598016828617407068833213270590392014475283067245477742898762466991410692256 : Int) * 1305317897089136274535489 * 122323969941088559600233651539622443753591644644643219818724595004372434295 := rfl
  have hBridge23 : ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH2) = N3.frac (45267456541715555220598016828617407068833213270590392014475283067245477742898762466991410692256) (159671667207096435475075924782906109373864857616587616113408896446403550707077864770662507298195255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159671667207096435475075924782906109373864857616587616113408896446403550707077864770662507298195255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159671667207096435475075924782906109373864857616587616113408896446403550707077864770662507298195255 + (45267456541715555220598016828617407068833213270590392014475283067245477742898762466991410692256 : Int) * 3) * (479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765 : Int) = (159807469576721582140737718833391961595071357256399387289452322295605287140306561058063481530272023 : Int) * 3 * 159671667207096435475075924782906109373864857616587616113408896446403550707077864770662507298195255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH2)) = N3.frac (159807469576721582140737718833391961595071357256399387289452322295605287140306561058063481530272023) (479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159807469576721582140737718833391961595071357256399387289452322295605287140306561058063481530272023 : Int) * 479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765 = (159807469576721582140737718833391961595071357256399387289452322295605287140306561058063481530272023 : Int) * 479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH2)) = q11EdgeS003G016082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 1 4 q11EdgeS003G016082F03LogH2 q11EdgeS003G016082F03LogH1 q11EdgeS003G016082F03LogH2_exact hBridge32
theorem q11EdgeS003G016082F03LogH0_exact : hsum (q11EdgeS003G016082F03LogY ^ 2) 0 6 = q11EdgeS003G016082F03LogH0 := by
  have hBridge1 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt2 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge6 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge8 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F03LogH0 = N3.frac (208520749618561621528900411693657609589177289146421469851142892474715819019887709688811924955219012567432443081559552890004) (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F03LogH1 = N3.frac (159807469576721582140737718833391961595071357256399387289452322295605287140306561058063481530272023) (479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765) := rfl
  have hInt19 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1848438411650644931649 : Int) * (159807469576721582140737718833391961595071357256399387289452322295605287140306561058063481530272023 : Int) * (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 : Int) = (98464755078101334667125622713874414466585072636494479760018829065046564954498471533176373876491275217480755776403985309 : Int) * 1305317897089136274535489 * 479015001621289306425227774348718328121594572849762848340226689339210652121233594311987521894585765 := rfl
  have hBridge23 : ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH1) = N3.frac (98464755078101334667125622713874414466585072636494479760018829065046564954498471533176373876491275217480755776403985309) (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 + (98464755078101334667125622713874414466585072636494479760018829065046564954498471533176373876491275217480755776403985309 : Int) * 1) * (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 : Int) = (208520749618561621528900411693657609589177289146421469851142892474715819019887709688811924955219012567432443081559552890004 : Int) * 1 * 208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH1)) = N3.frac (208520749618561621528900411693657609589177289146421469851142892474715819019887709688811924955219012567432443081559552890004) (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208520749618561621528900411693657609589177289146421469851142892474715819019887709688811924955219012567432443081559552890004 : Int) * 208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 = (208520749618561621528900411693657609589177289146421469851142892474715819019887709688811924955219012567432443081559552890004 : Int) * 208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F03LogY ^ 2) * q11EdgeS003G016082F03LogH1)) = q11EdgeS003G016082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 0 5 q11EdgeS003G016082F03LogH1 q11EdgeS003G016082F03LogH0 q11EdgeS003G016082F03LogH1_exact hBridge32
theorem q11EdgeS003G016082F03LogP0_exact : (q11EdgeS003G016082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F03LogP0 := by
  have hBridge1 : q11EdgeS003G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082F03LogP1_exact : (q11EdgeS003G016082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F03LogP1 := by
  have hBridge1 : q11EdgeS003G016082F03LogP1 = N3.frac (1848438411650644931649) (1305317897089136274535489) := rfl
  have hBridge2 : q11EdgeS003G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt4 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge8 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge10 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1848438411650644931649 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1 * 1305317897089136274535489 := rfl
  have hBridge15 : (q11EdgeS003G016082F03LogP0 * (q11EdgeS003G016082F03LogY ^ 2)) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848438411650644931649 : Int) * 1305317897089136274535489 = (1848438411650644931649 : Int) * 1305317897089136274535489 := rfl
  have hBridge19 : (q11EdgeS003G016082F03LogP0 * (q11EdgeS003G016082F03LogY ^ 2)) = q11EdgeS003G016082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 0 q11EdgeS003G016082F03LogP0 q11EdgeS003G016082F03LogP1 q11EdgeS003G016082F03LogP0_exact hBridge19
theorem q11EdgeS003G016082F03LogP2_exact : (q11EdgeS003G016082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F03LogP2 := by
  have hBridge1 : q11EdgeS003G016082F03LogP2 = N3.frac (3416724561665559088588301166558531881859201) (1703854812461204957854103582131332064742720469121) := rfl
  have hBridge2 : q11EdgeS003G016082F03LogP1 = N3.frac (1848438411650644931649) (1305317897089136274535489) := rfl
  have hBridge3 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt4 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge8 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge10 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge9.trans hBridge8
  have hInt11 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1703854812461204957854103582131332064742720469121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1848438411650644931649 : Int) * (1848438411650644931649 : Int) * (1703854812461204957854103582131332064742720469121 : Int) = (3416724561665559088588301166558531881859201 : Int) * 1305317897089136274535489 * 1305317897089136274535489 := rfl
  have hBridge15 : (q11EdgeS003G016082F03LogP1 * (q11EdgeS003G016082F03LogY ^ 2)) = N3.frac (3416724561665559088588301166558531881859201) (1703854812461204957854103582131332064742720469121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1703854812461204957854103582131332064742720469121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1703854812461204957854103582131332064742720469121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3416724561665559088588301166558531881859201 : Int) * 1703854812461204957854103582131332064742720469121 = (3416724561665559088588301166558531881859201 : Int) * 1703854812461204957854103582131332064742720469121 := rfl
  have hBridge19 : (q11EdgeS003G016082F03LogP1 * (q11EdgeS003G016082F03LogY ^ 2)) = q11EdgeS003G016082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 1 q11EdgeS003G016082F03LogP1 q11EdgeS003G016082F03LogP2 q11EdgeS003G016082F03LogP1_exact hBridge19
theorem q11EdgeS003G016082F03LogP3_exact : (q11EdgeS003G016082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F03LogP3 := by
  have hBridge1 : q11EdgeS003G016082F03LogP3 = N3.frac (6315604921812832074025114820294804958613164162999678177686752449) (2224072180747064720004248209811317159156211720811694905794992636443135169) := rfl
  have hBridge2 : q11EdgeS003G016082F03LogP2 = N3.frac (3416724561665559088588301166558531881859201) (1703854812461204957854103582131332064742720469121) := rfl
  have hBridge3 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt4 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge8 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge10 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge9.trans hBridge8
  have hInt11 : (1703854812461204957854103582131332064742720469121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2224072180747064720004248209811317159156211720811694905794992636443135169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3416724561665559088588301166558531881859201 : Int) * (1848438411650644931649 : Int) * (2224072180747064720004248209811317159156211720811694905794992636443135169 : Int) = (6315604921812832074025114820294804958613164162999678177686752449 : Int) * 1703854812461204957854103582131332064742720469121 * 1305317897089136274535489 := rfl
  have hBridge15 : (q11EdgeS003G016082F03LogP2 * (q11EdgeS003G016082F03LogY ^ 2)) = N3.frac (6315604921812832074025114820294804958613164162999678177686752449) (2224072180747064720004248209811317159156211720811694905794992636443135169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2224072180747064720004248209811317159156211720811694905794992636443135169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2224072180747064720004248209811317159156211720811694905794992636443135169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6315604921812832074025114820294804958613164162999678177686752449 : Int) * 2224072180747064720004248209811317159156211720811694905794992636443135169 = (6315604921812832074025114820294804958613164162999678177686752449 : Int) * 2224072180747064720004248209811317159156211720811694905794992636443135169 := rfl
  have hBridge19 : (q11EdgeS003G016082F03LogP2 * (q11EdgeS003G016082F03LogY ^ 2)) = q11EdgeS003G016082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 2 q11EdgeS003G016082F03LogP2 q11EdgeS003G016082F03LogP3 q11EdgeS003G016082F03LogP2_exact hBridge19
theorem q11EdgeS003G016082F03LogP4_exact : (q11EdgeS003G016082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F03LogP4 := by
  have hBridge1 : q11EdgeS003G016082F03LogP4 = N3.frac (11674006730288706890995815726493465569813928219463918594941218255309912463112388358401) (2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641) := rfl
  have hBridge2 : q11EdgeS003G016082F03LogP3 = N3.frac (6315604921812832074025114820294804958613164162999678177686752449) (2224072180747064720004248209811317159156211720811694905794992636443135169) := rfl
  have hBridge3 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt4 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge8 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge10 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge9.trans hBridge8
  have hInt11 : (2224072180747064720004248209811317159156211720811694905794992636443135169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6315604921812832074025114820294804958613164162999678177686752449 : Int) * (1848438411650644931649 : Int) * (2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641 : Int) = (11674006730288706890995815726493465569813928219463918594941218255309912463112388358401 : Int) * 2224072180747064720004248209811317159156211720811694905794992636443135169 * 1305317897089136274535489 := rfl
  have hBridge15 : (q11EdgeS003G016082F03LogP3 * (q11EdgeS003G016082F03LogY ^ 2)) = N3.frac (11674006730288706890995815726493465569813928219463918594941218255309912463112388358401) (2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11674006730288706890995815726493465569813928219463918594941218255309912463112388358401 : Int) * 2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641 = (11674006730288706890995815726493465569813928219463918594941218255309912463112388358401 : Int) * 2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641 := rfl
  have hBridge19 : (q11EdgeS003G016082F03LogP3 * (q11EdgeS003G016082F03LogY ^ 2)) = q11EdgeS003G016082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 3 q11EdgeS003G016082F03LogP3 q11EdgeS003G016082F03LogP4 q11EdgeS003G016082F03LogP3_exact hBridge19
theorem q11EdgeS003G016082F03LogP5_exact : (q11EdgeS003G016082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F03LogP5 := by
  have hBridge1 : q11EdgeS003G016082F03LogP5 = N3.frac (21578682458133796247935717502256959916659407227770663123467791695876475974763468277491576098067961959933249) (3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449) := rfl
  have hBridge2 : q11EdgeS003G016082F03LogP4 = N3.frac (11674006730288706890995815726493465569813928219463918594941218255309912463112388358401) (2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641) := rfl
  have hBridge3 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt4 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge8 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge10 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge9.trans hBridge8
  have hInt11 : (2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11674006730288706890995815726493465569813928219463918594941218255309912463112388358401 : Int) * (1848438411650644931649 : Int) * (3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449 : Int) = (21578682458133796247935717502256959916659407227770663123467791695876475974763468277491576098067961959933249 : Int) * 2903121221947207917728653177871020170433906502119774838425616299025519103765052086739318314512641 * 1305317897089136274535489 := rfl
  have hBridge15 : (q11EdgeS003G016082F03LogP4 * (q11EdgeS003G016082F03LogY ^ 2)) = N3.frac (21578682458133796247935717502256959916659407227770663123467791695876475974763468277491576098067961959933249) (3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21578682458133796247935717502256959916659407227770663123467791695876475974763468277491576098067961959933249 : Int) * 3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449 = (21578682458133796247935717502256959916659407227770663123467791695876475974763468277491576098067961959933249 : Int) * 3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449 := rfl
  have hBridge19 : (q11EdgeS003G016082F03LogP4 * (q11EdgeS003G016082F03LogY ^ 2)) = q11EdgeS003G016082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 4 q11EdgeS003G016082F03LogP4 q11EdgeS003G016082F03LogP5 q11EdgeS003G016082F03LogP4_exact hBridge19
theorem q11EdgeS003G016082F03LogP6_exact : (q11EdgeS003G016082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F03LogP6 := by
  have hBridge1 : q11EdgeS003G016082F03LogP6 = N3.frac (39886865528426468734979998853851771473642359812511712368484801374621014678887980909442403454949010070728171678004839872207497601) (4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561) := rfl
  have hBridge2 : q11EdgeS003G016082F03LogP5 = N3.frac (21578682458133796247935717502256959916659407227770663123467791695876475974763468277491576098067961959933249) (3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449) := rfl
  have hBridge3 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hInt4 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge8 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge10 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge9.trans hBridge8
  have hInt11 : (3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21578682458133796247935717502256959916659407227770663123467791695876475974763468277491576098067961959933249 : Int) * (1848438411650644931649 : Int) * (4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561 : Int) = (39886865528426468734979998853851771473642359812511712368484801374621014678887980909442403454949010070728171678004839872207497601 : Int) * 3789496088426973094440605201289886094085649164977908643116052248102741317362422022132340883297136750767544769559693616449 * 1305317897089136274535489 := rfl
  have hBridge15 : (q11EdgeS003G016082F03LogP5 * (q11EdgeS003G016082F03LogY ^ 2)) = N3.frac (39886865528426468734979998853851771473642359812511712368484801374621014678887980909442403454949010070728171678004839872207497601) (4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39886865528426468734979998853851771473642359812511712368484801374621014678887980909442403454949010070728171678004839872207497601 : Int) * 4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561 = (39886865528426468734979998853851771473642359812511712368484801374621014678887980909442403454949010070728171678004839872207497601 : Int) * 4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561 := rfl
  have hBridge19 : (q11EdgeS003G016082F03LogP5 * (q11EdgeS003G016082F03LogY ^ 2)) = q11EdgeS003G016082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03LogY ^ 2) 5 q11EdgeS003G016082F03LogP5 q11EdgeS003G016082F03LogP6 q11EdgeS003G016082F03LogP5_exact hBridge19
def q11EdgeS003G016082F03LogPositive : QI := ⟨((1946703596421 : Rat) / 549755813888), ((973351798211 : Rat) / 274877906944)⟩
theorem q11EdgeS003G016082F03LogPositive_exact : logPos q11EdgeS003G016082F03LogArgument q11EdgeS003G016082F03LogK = q11EdgeS003G016082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082F03LogArgument q11EdgeS003G016082F03LogK q11EdgeS003G016082F03LogDown q11EdgeS003G016082F03LogUp q11EdgeS003G016082F03LogY q11EdgeS003G016082F03LogH0 q11EdgeS003G016082F03LogP6 q11EdgeS003G016082F03LogPositive
    q11EdgeS003G016082F03LogDown_exact q11EdgeS003G016082F03LogUp_exact q11EdgeS003G016082F03LogY_exact q11EdgeS003G016082F03LogH0_exact q11EdgeS003G016082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F03LogDown = N3.frac (592749283295) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G016082F03LogUp = N3.frac (1185498566591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082F03LogY = N3.frac (42993469407) (1142505097183) := rfl
  have hBridge7 : q11EdgeS003G016082F03LogH0 = N3.frac (208520749618561621528900411693657609589177289146421469851142892474715819019887709688811924955219012567432443081559552890004) (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695) := rfl
  have hBridge8 : q11EdgeS003G016082F03LogP6 = N3.frac (39886865528426468734979998853851771473642359812511712368484801374621014678887980909442403454949010070728171678004839872207497601) (4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (592749283295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592749283294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1142505097183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142505097182 rfl
  have hInt15 : (0 : Int) * 1142505097183 ≤ (42993469407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42993469407 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G016082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42993469407 : Int) * (208520749618561621528900411693657609589177289146421469851142892474715819019887709688811924955219012567432443081559552890004 : Int) * (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 : Int) = (8965030469450335994547092416500973493805043619215864607573084791597185086050490971081232985738988461802655266166299443024985410107628 : Int) * 1142505097183 * 208422284863483520194233286070943735174710704073784975371382873645650772454933211217278748581342521292214962325783148904695 := rfl
  have hBridge21 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0) = N3.frac (8965030469450335994547092416500973493805043619215864607573084791597185086050490971081232985738988461802655266166299443024985410107628) (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8965030469450335994547092416500973493805043619215864607573084791597185086050490971081232985738988461802655266166299443024985410107628 : Int) * (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 : Int) = (17930060938900671989094184833001946987610087238431729215146169583194370172100981942162465971477976923605310532332598886049970820215256 : Int) * 1 * 238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) = N3.frac (17930060938900671989094184833001946987610087238431729215146169583194370172100981942162465971477976923605310532332598886049970820215256) (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5651398110160907358428145446669666352937915846186350088857718237950112623622581751853729440162642138287612883364053158006483427849022638183550545206037933663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42993469407 : Int) * (39886865528426468734979998853851771473642359812511712368484801374621014678887980909442403454949010070728171678004839872207497601 : Int) * (5651398110160907358428145446669666352937915846186350088857718237950112623622581751853729440162642138287612883364053158006483427849022638183550545206037933663 : Int) = (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607 : Int) * 1142505097183 * 4946497065173004121399981546387332861018329384853497779563541101900208504693299933256101309434049377077905366542794929806034778411599746004658561 := rfl
  have hBridge31 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) = N3.frac (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607) (5651398110160907358428145446669666352937915846186350088857718237950112623622581751853729440162642138287612883364053158006483427849022638183550545206037933663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1142505097183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42993469407 : Int) * (42993469407 : Int) * (1305317897089136274535489 : Int) = (1848438411650644931649 : Int) * 1142505097183 * 1142505097183 := rfl
  have hBridge36 : (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) = N3.frac (1848438411650644931649) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G016082F03LogY ^ 2) = (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogY) := pow_two q11EdgeS003G016082F03LogY
  have hBridge38 : (q11EdgeS003G016082F03LogY ^ 2) = N3.frac (1848438411650644931649) (1305317897089136274535489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1305317897089136274535489 - (1848438411650644931649 : Int) * 1) * (1305317897089136274535489 : Int) = (1303469458677485629603840 : Int) * 1 * 1305317897089136274535489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2)) = N3.frac (1303469458677485629603840) (1305317897089136274535489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5651398110160907358428145446669666352937915846186350088857718237950112623622581751853729440162642138287612883364053158006483427849022638183550545206037933663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1305317897089136274535489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5643395261682658124716754055318370538090185046080243294812338947045918177194817019543525673449398602946232438995418310796999448169919834576168149618817761280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1303469458677485629603840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607 : Int) * 1305317897089136274535489 * (5643395261682658124716754055318370538090185046080243294812338947045918177194817019543525673449398602946232438995418310796999448169919834576168149618817761280 : Int) = (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607 : Int) * 5651398110160907358428145446669666352937915846186350088857718237950112623622581751853729440162642138287612883364053158006483427849022638183550545206037933663 * (1303469458677485629603840 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))) = N3.frac (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607) (5643395261682658124716754055318370538090185046080243294812338947045918177194817019543525673449398602946232438995418310796999448169919834576168149618817761280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5643395261682658124716754055318370538090185046080243294812338947045918177194817019543525673449398602946232438995418310796999448169919834576168149618817761280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607 : Int) * (2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640 : Int) = (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607 : Int) * 1 * 5643395261682658124716754055318370538090185046080243294812338947045918177194817019543525673449398602946232438995418310796999448169919834576168149618817761280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2)))) = N3.frac (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607) (2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G016082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G016082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G016082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G016082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1185498566591 : Int) * 549755813888 - (592749283295 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G016082F03LogUp - q11EdgeS003G016082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1185498566590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (592749283295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1185498566590 : Int) = (1 : Int) * 1099511627776 * (592749283295 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G016082F03LogUp - q11EdgeS003G016082F03LogDown) / q11EdgeS003G016082F03LogDown) = N3.frac (1) (1185498566590) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17930060938900671989094184833001946987610087238431729215146169583194370172100981942162465971477976923605310532332598886049970820215256 : Int) * 2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640 - (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607 : Int) * 238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185) * (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) = (2337128682608318846885049873149691511390356684790006157241381979588210422336497232697264186534336189326923709287560409073194445365783233676328886352667099627 : Int) * 238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 * 2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) = N3.frac (2337128682608318846885049873149691511390356684790006157241381979588210422336497232697264186534336189326923709287560409073194445365783233676328886352667099627) (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G016082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2337128682608318846885049873149691511390356684790006157241381979588210422336497232697264186534336189326923709287560409073194445365783233676328886352667099627 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040) * (592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 : Int) = (2096347338279290636965713243876236182538598075261994363794351503736614625143307535558504266766561057369512180527850861964999752390027853772447951393051230105648945608249343 : Int) * 31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) + ((q11EdgeS003G016082F03LogK : Rat) * L2.lo)) = N3.frac (2096347338279290636965713243876236182538598075261994363794351503736614625143307535558504266766561057369512180527850861964999752390027853772447951393051230105648945608249343) (592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17930060938900671989094184833001946987610087238431729215146169583194370172100981942162465971477976923605310532332598886049970820215256 : Int) * 2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640 + (1714874732837526272406404571479971200964798103458508561543634818844240140816068336010112010368901367220786555251344937843686837664619392607 : Int) * 238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185) * (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) = (2337128682608318884612293995575269504331257257349372578466940255675398776296463247270547284487839581549387937403390487930498660895371866237439314974293736981 : Int) * 238123522823057149127431443538657012388307868441730057289327051571626045288902487969571322376727360669572302273345560245942320979974185 * 2821697630841329062358377027659185269045092523040121647406169473522959088597408509771762836724699301473116219497709155398499724084959917288084074809408880640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) = N3.frac (2337128682608318884612293995575269504331257257349372578466940255675398776296463247270547284487839581549387937403390487930498660895371866237439314974293736981) (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1185498566590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2337128682608318884612293995575269504331257257349372578466940255675398776296463247270547284487839581549387937403390487930498660895371866237439314974293736981 : Int) * 1185498566590 + (1 : Int) * 31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040) * (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) = (2337128682634500842831387500861447116785160678276575116648999803264976148362978172481623151561435543731724372746346256265127669119707737861409204139074633237 : Int) * 31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 * 1185498566590 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) + ((q11EdgeS003G016082F03LogUp - q11EdgeS003G016082F03LogDown) / q11EdgeS003G016082F03LogDown)) = N3.frac (2337128682634500842831387500861447116785160678276575116648999803264976148362978172481623151561435543731724372746346256265127669119707737861409204139074633237) (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G016082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2337128682634500842831387500861447116785160678276575116648999803264976148362978172481623151561435543731724372746346256265127669119707737861409204139074633237 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040) * (592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 : Int) = (2096347338279790018910398817404679112833102521864011273378494148856166711337037322637898067786228812924517208670372611628790543249751870109499301082746213188627091667562497 : Int) * 31038673939254619685942147304251037959496017753441338121467864208752549974571493607489391203971692316204278414474800709383496964934559090168924822903497687040 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) + ((q11EdgeS003G016082F03LogUp - q11EdgeS003G016082F03LogDown) / q11EdgeS003G016082F03LogDown)) + ((q11EdgeS003G016082F03LogK : Rat) * L2.hi)) = N3.frac (2096347338279790018910398817404679112833102521864011273378494148856166711337037322637898067786228812924517208670372611628790543249751870109499301082746213188627091667562497) (592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3893407192842 : Int) * 592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 ≤ (2096347338279290636965713243876236182538598075261994363794351503736614625143307535558504266766561057369512180527850861964999752390027853772447951393051230105648945608249343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85028531625870049583510645046227500743170151692765884471194982644345295739742209998809909221963403634398288261857904287579576595877087531063491334975038544321535612551168 rfl
  have hInt114 : (2096347338279290636965713243876236182538598075261994363794351503736614625143307535558504266766561057369512180527850861964999752390027853772447951393051230105648945608249343 : Int) * 1099511627776 < ((3893407192842 : Int)+1) * 592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506987191397632675749553382821109496470117540442879755357827695897840487161477989728999829012970302958243130471258259145180604162304657810598435371405761455678464387448831 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) + ((q11EdgeS003G016082F03LogK : Rat) * L2.lo))) = N3.frac (3893407192842) 1099511627776 := root129_rdn_cert (3893407192842 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3893407192844 : Int)-1) * 592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 < (2096347338279790018910398817404679112833102521864011273378494148856166711337037322637898067786228812924517208670372611628790543249751870109499301082746213188627091667562497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42089063485546667012868740008777654183566761094815217419188718986653789200693116729742671971074493890535563846934925748355076709441899603724907134678490054407334681116671 rfl
  have hInt118 : (2096347338279790018910398817404679112833102521864011273378494148856166711337037322637898067786228812924517208670372611628790543249751870109499301082746213188627091667562497 : Int) * 1099511627776 ≤ (3893407192844 : Int) * 592015723023502725333064027867336997213287692135645639829022678542185782901220199727809738234933706592641418733116163432760180758181745341661926706380800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549926659537956058320195287858559343029720931040830422409833959555531993700527082998067066263859212702105854886181237684405104048739845737937019571702309945592665318883328 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) + ((q11EdgeS003G016082F03LogUp - q11EdgeS003G016082F03LogDown) / q11EdgeS003G016082F03LogDown)) + ((q11EdgeS003G016082F03LogK : Rat) * L2.hi))) = N3.frac (3893407192844) 1099511627776 := root129_rup_cert (3893407192844 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G016082F03LogPositive.lo = N3.frac (1946703596421) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G016082F03LogPositive.hi = N3.frac (973351798211) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3893407192842 : Int) * 549755813888 = (1946703596421 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) + ((q11EdgeS003G016082F03LogK : Rat) * L2.lo))) = q11EdgeS003G016082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3893407192844 : Int) * 274877906944 = (973351798211 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F03LogY * q11EdgeS003G016082F03LogP6) / ((1 : Rat) - (q11EdgeS003G016082F03LogY ^ 2))))) + ((q11EdgeS003G016082F03LogUp - q11EdgeS003G016082F03LogDown) / q11EdgeS003G016082F03LogDown)) + ((q11EdgeS003G016082F03LogK : Rat) * L2.hi))) = q11EdgeS003G016082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G016082F03LogValue : QI := ⟨((1946703596421 : Rat) / 549755813888), ((973351798211 : Rat) / 274877906944)⟩
theorem q11EdgeS003G016082F03LogValue_exact : logI q11EdgeS003G016082F03LogArgument = q11EdgeS003G016082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082F03LogArgument q11EdgeS003G016082F03LogK q11EdgeS003G016082F03LogPositive q11EdgeS003G016082F03LogValue q11EdgeS003G016082F03LogK_exact q11EdgeS003G016082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F03LogArgument = N3.frac (217207967422710125750351625517470665107321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (217207967422710125750351625517470665107321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217207967422710125750351625517470665107320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F03LogPositive.lo = N3.frac (1946703596421) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G016082F03LogPositive.hi = N3.frac (973351798211) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G016082F03LogValue.lo = N3.frac (1946703596421) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G016082F03LogValue.hi = N3.frac (973351798211) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1946703596421 : Int) * 549755813888 = (1946703596421 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G016082F03LogPositive.lo = q11EdgeS003G016082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (973351798211 : Int) * 274877906944 = (973351798211 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G016082F03LogPositive.hi = q11EdgeS003G016082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082F03AtanMagnitude : Rat := ((465519799941017302389 : Rat) / 22344647806250000000)
def q11EdgeS003G016082F03AtanReduced : Rat := ((22344647806250000000 : Rat) / 465519799941017302389)
def q11EdgeS003G016082F03AtanRatio : Rat := ((22344647806250000000 : Rat) / 465519799941017302389)
def q11EdgeS003G016082F03AtanDown : Rat := ((52775843443 : Rat) / 1099511627776)
def q11EdgeS003G016082F03AtanUp : Rat := ((13193960861 : Rat) / 274877906944)
def q11EdgeS003G016082F03AtanIndex : Nat := 0
theorem q11EdgeS003G016082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082F03AtanArgument = q11EdgeS003G016082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082F03AtanArgument = N3.frac (465519799941017302389) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (465519799941017302389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465519799941017302389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082F03AtanMagnitude = N3.frac (465519799941017302389) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (465519799941017302389 : Int) * 22344647806250000000 = (465519799941017302389 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082F03AtanArgument = q11EdgeS003G016082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082F03AtanMagnitude = q11EdgeS003G016082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G016082F03AtanMagnitude = N3.frac (465519799941017302389) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (465519799941017302389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443175152134767302388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (465519799941017302389 : Int) = (22344647806250000000 : Int) * 1 * (465519799941017302389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082F03AtanMagnitude) = N3.frac (22344647806250000000) (465519799941017302389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082F03AtanReduced = N3.frac (22344647806250000000) (465519799941017302389) := rfl
  have hInt14 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 465519799941017302389 = (22344647806250000000 : Int) * 465519799941017302389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082F03AtanMagnitude) = q11EdgeS003G016082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082F03AtanIndex_exact : atIdx q11EdgeS003G016082F03AtanReduced = q11EdgeS003G016082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G016082F03AtanReduced = N3.frac (22344647806250000000) (465519799941017302389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (465519799941017302389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465519799941017302388 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22344647806250000000 : Int) * 8 < (1 : Int) * 465519799941017302389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286762617491017302388 rfl
  have hBridge13 : q11EdgeS003G016082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G016082F03AtanIndex]
theorem q11EdgeS003G016082F03AtanRatio_exact : (q11EdgeS003G016082F03AtanReduced - (q11EdgeS003G016082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082F03AtanReduced * ((q11EdgeS003G016082F03AtanIndex : Rat) / 4)) = q11EdgeS003G016082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G016082F03AtanReduced = N3.frac (22344647806250000000) (465519799941017302389) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G016082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G016082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G016082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 1 - (0 : Int) * 465519799941017302389) * (465519799941017302389 : Int) = (22344647806250000000 : Int) * 465519799941017302389 * 1 := rfl
  have hBridge16 : (q11EdgeS003G016082F03AtanReduced - ((q11EdgeS003G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (22344647806250000000) (465519799941017302389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 465519799941017302389 * 1 := rfl
  have hBridge22 : (q11EdgeS003G016082F03AtanReduced * ((q11EdgeS003G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082F03AtanReduced * ((q11EdgeS003G016082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22344647806250000000 : Int) * 1 * (465519799941017302389 : Int) = (22344647806250000000 : Int) * 465519799941017302389 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F03AtanReduced - ((q11EdgeS003G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F03AtanReduced * ((q11EdgeS003G016082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22344647806250000000) (465519799941017302389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082F03AtanRatio = N3.frac (22344647806250000000) (465519799941017302389) := rfl
  have hInt35 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (465519799941017302389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22344647806250000000 : Int) * 465519799941017302389 = (22344647806250000000 : Int) * 465519799941017302389 := rfl
  have hBridge38 : ((q11EdgeS003G016082F03AtanReduced - ((q11EdgeS003G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F03AtanReduced * ((q11EdgeS003G016082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082F03AtanDown_exact : rdn q11EdgeS003G016082F03AtanRatio = q11EdgeS003G016082F03AtanDown := by
  have hBridge1 : q11EdgeS003G016082F03AtanRatio = N3.frac (22344647806250000000) (465519799941017302389) := rfl
  have hInt2 : 0 < (465519799941017302389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52775843443 : Int) * 465519799941017302389 ≤ (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227555181363946114673 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 < ((52775843443 : Int)+1) * 465519799941017302389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237964618577071187715 rfl
  have hBridge5 : (rdn q11EdgeS003G016082F03AtanRatio) = N3.frac (52775843443) 1099511627776 := root129_rdn_cert (52775843443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52775843443 : Int) * 1099511627776 = (52775843443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082F03AtanRatio) = q11EdgeS003G016082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082F03AtanUp_exact : rup q11EdgeS003G016082F03AtanRatio = q11EdgeS003G016082F03AtanUp := by
  have hBridge1 : q11EdgeS003G016082F03AtanRatio = N3.frac (22344647806250000000) (465519799941017302389) := rfl
  have hInt2 : 0 < (465519799941017302389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52775843444 : Int)-1) * 465519799941017302389 < (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227555181363946114672 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 ≤ (52775843444 : Int) * 465519799941017302389 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237964618577071187716 rfl
  have hBridge5 : (rup q11EdgeS003G016082F03AtanRatio) = N3.frac (52775843444) 1099511627776 := root129_rup_cert (52775843444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F03AtanUp = N3.frac (13193960861) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52775843444 : Int) * 274877906944 = (13193960861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082F03AtanRatio) = q11EdgeS003G016082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082F03AtanH0 : Rat := ((8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G016082F03AtanH1 : Rat := ((2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G016082F03AtanH2 : Rat := ((1222413620699816361330811209949921451273119382435402762054531195674969957213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G016082F03AtanH3 : Rat := ((144429875779356626634237117285257060840438811416239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G016082F03AtanH4 : Rat := ((13273116408900840506919695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F03AtanP1 : Rat := ((2785289651120046094249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082F03AtanP2 : Rat := ((7757838440636428088923831698942439790874001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082F03AtanP3 : Rat := ((21607827123765919214298411996235786447325417151024919174129720249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082F03AtanP4 : Rat := ((60184057271016246185503120284663574142492694473089875320100155255190026738563457748001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082F03AtanP5 : Rat := ((167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082F03AtanP6 : Rat := ((466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082F03AtanH6_exact : hsum (-q11EdgeS003G016082F03AtanDown ^ 2) 6 0 = q11EdgeS003G016082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge8 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (-2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082F03AtanH5_exact : hsum (-q11EdgeS003G016082F03AtanDown ^ 2) 5 1 = q11EdgeS003G016082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge8 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (-2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2785289651120046094249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH6)) = q11EdgeS003G016082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F03AtanDown ^ 2) 5 0 q11EdgeS003G016082F03AtanH6 q11EdgeS003G016082F03AtanH5 q11EdgeS003G016082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a2abe73273d9dd66 : q11EdgeS003G016082F03AtanH4 = N3.frac (13273116408900840506919695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanH4_exact : hsum (-q11EdgeS003G016082F03AtanDown ^ 2) 4 2 = q11EdgeS003G016082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge8 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (-2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F03AtanH4 = N3.frac (13273116408900840506919695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2abe73273d9dd66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2785289651120046094249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2785289651120046094249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH5) = N3.frac (-2785289651120046094249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2785289651120046094249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273116408900840506919695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH5)) = N3.frac (13273116408900840506919695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273116408900840506919695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273116408900840506919695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH5)) = q11EdgeS003G016082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F03AtanDown ^ 2) 4 1 q11EdgeS003G016082F03AtanH5 q11EdgeS003G016082F03AtanH4 q11EdgeS003G016082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_880dfd8aa2809f36 : q11EdgeS003G016082F03AtanH3 = N3.frac (144429875779356626634237117285257060840438811416239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanH3_exact : hsum (-q11EdgeS003G016082F03AtanDown ^ 2) 3 3 = q11EdgeS003G016082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge8 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (-2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F03AtanH3 = N3.frac (144429875779356626634237117285257060840438811416239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_880dfd8aa2809f36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F03AtanH4 = N3.frac (13273116408900840506919695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2abe73273d9dd66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2785289651120046094249 : Int) * (13273116408900840506919695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-36969473771823181132525879093565443642644334055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH4) = N3.frac (-36969473771823181132525879093565443642644334055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-36969473771823181132525879093565443642644334055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144429875779356626634237117285257060840438811416239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH4)) = N3.frac (144429875779356626634237117285257060840438811416239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144429875779356626634237117285257060840438811416239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144429875779356626634237117285257060840438811416239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH4)) = q11EdgeS003G016082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F03AtanDown ^ 2) 3 2 q11EdgeS003G016082F03AtanH4 q11EdgeS003G016082F03AtanH3 q11EdgeS003G016082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce2e73dac9664b80 : q11EdgeS003G016082F03AtanH2 = N3.frac (1222413620699816361330811209949921451273119382435402762054531195674969957213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanH2_exact : hsum (-q11EdgeS003G016082F03AtanDown ^ 2) 2 4 = q11EdgeS003G016082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge8 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (-2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F03AtanH2 = N3.frac (1222413620699816361330811209949921451273119382435402762054531195674969957213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce2e73dac9664b80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F03AtanH3 = N3.frac (144429875779356626634237117285257060840438811416239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_880dfd8aa2809f36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2785289651120046094249 : Int) * (144429875779356626634237117285257060840438811416239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-402279038320795814082791612984216039065391619880235184748380364163109511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH3) = N3.frac (-402279038320795814082791612984216039065391619880235184748380364163109511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-402279038320795814082791612984216039065391619880235184748380364163109511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222413620699816361330811209949921451273119382435402762054531195674969957213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH3)) = N3.frac (1222413620699816361330811209949921451273119382435402762054531195674969957213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222413620699816361330811209949921451273119382435402762054531195674969957213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222413620699816361330811209949921451273119382435402762054531195674969957213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH3)) = q11EdgeS003G016082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F03AtanDown ^ 2) 2 3 q11EdgeS003G016082F03AtanH3 q11EdgeS003G016082F03AtanH2 q11EdgeS003G016082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c03f749ca1483b8 : q11EdgeS003G016082F03AtanH1 = N3.frac (2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanH1_exact : hsum (-q11EdgeS003G016082F03AtanDown ^ 2) 1 5 = q11EdgeS003G016082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge8 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (-2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F03AtanH1 = N3.frac (2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c03f749ca1483b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F03AtanH2 = N3.frac (1222413620699816361330811209949921451273119382435402762054531195674969957213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce2e73dac9664b80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2785289651120046094249 : Int) * (1222413620699816361330811209949921451273119382435402762054531195674969957213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3404776007123383869536976542757615248071194187494518239591370272098022954354789807316835295368037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH2) = N3.frac (-3404776007123383869536976542757615248071194187494518239591370272098022954354789807316835295368037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3404776007123383869536976542757615248071194187494518239591370272098022954354789807316835295368037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH2)) = N3.frac (2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH2)) = q11EdgeS003G016082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F03AtanDown ^ 2) 1 4 q11EdgeS003G016082F03AtanH2 q11EdgeS003G016082F03AtanH1 q11EdgeS003G016082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_93425d472babd24f : q11EdgeS003G016082F03AtanH0 = N3.frac (8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanH0_exact : hsum (-q11EdgeS003G016082F03AtanDown ^ 2) 0 6 = q11EdgeS003G016082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge8 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (-2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F03AtanH0 = N3.frac (8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93425d472babd24f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F03AtanH1 = N3.frac (2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c03f749ca1483b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2785289651120046094249 : Int) * (2463660250481527761296713094083075077118052529134439431049241686762565760322285045469204375116377243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6862007399542019830835753750531913541099147849615986812199586675869077310921685666766148760399006814382075965856616775507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH1) = N3.frac (-6862007399542019830835753750531913541099147849615986812199586675869077310921685666766148760399006814382075965856616775507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6862007399542019830835753750531913541099147849615986812199586675869077310921685666766148760399006814382075965856616775507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH1)) = N3.frac (8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F03AtanDown ^ 2)) * q11EdgeS003G016082F03AtanH1)) = q11EdgeS003G016082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F03AtanDown ^ 2) 0 5 q11EdgeS003G016082F03AtanH1 q11EdgeS003G016082F03AtanH0 q11EdgeS003G016082F03AtanH1_exact hBridge33
theorem q11EdgeS003G016082F03AtanP0_exact : (q11EdgeS003G016082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2901a4f053ddba11 : q11EdgeS003G016082F03AtanP1 = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanP1_exact : (q11EdgeS003G016082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G016082F03AtanP1 = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2901a4f053ddba11
  have hBridge2 : q11EdgeS003G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge10 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2785289651120046094249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F03AtanP0 * (q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2785289651120046094249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2785289651120046094249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F03AtanP0 * (q11EdgeS003G016082F03AtanDown ^ 2)) = q11EdgeS003G016082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03AtanDown ^ 2) 0 q11EdgeS003G016082F03AtanP0 q11EdgeS003G016082F03AtanP1 q11EdgeS003G016082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79c059d6e14ec870 : q11EdgeS003G016082F03AtanP2 = N3.frac (7757838440636428088923831698942439790874001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanP2_exact : (q11EdgeS003G016082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G016082F03AtanP2 = N3.frac (7757838440636428088923831698942439790874001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79c059d6e14ec870
  have hBridge2 : q11EdgeS003G016082F03AtanP1 = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2901a4f053ddba11
  have hBridge3 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge10 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2785289651120046094249 : Int) * (2785289651120046094249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7757838440636428088923831698942439790874001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F03AtanP1 * (q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (7757838440636428088923831698942439790874001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7757838440636428088923831698942439790874001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7757838440636428088923831698942439790874001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F03AtanP1 * (q11EdgeS003G016082F03AtanDown ^ 2)) = q11EdgeS003G016082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03AtanDown ^ 2) 1 q11EdgeS003G016082F03AtanP1 q11EdgeS003G016082F03AtanP2 q11EdgeS003G016082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ffc738ee9626cedc : q11EdgeS003G016082F03AtanP3 = N3.frac (21607827123765919214298411996235786447325417151024919174129720249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanP3_exact : (q11EdgeS003G016082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G016082F03AtanP3 = N3.frac (21607827123765919214298411996235786447325417151024919174129720249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffc738ee9626cedc
  have hBridge2 : q11EdgeS003G016082F03AtanP2 = N3.frac (7757838440636428088923831698942439790874001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79c059d6e14ec870
  have hBridge3 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge10 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7757838440636428088923831698942439790874001 : Int) * (2785289651120046094249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21607827123765919214298411996235786447325417151024919174129720249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F03AtanP2 * (q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (21607827123765919214298411996235786447325417151024919174129720249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21607827123765919214298411996235786447325417151024919174129720249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21607827123765919214298411996235786447325417151024919174129720249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F03AtanP2 * (q11EdgeS003G016082F03AtanDown ^ 2)) = q11EdgeS003G016082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03AtanDown ^ 2) 2 q11EdgeS003G016082F03AtanP2 q11EdgeS003G016082F03AtanP3 q11EdgeS003G016082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5abe20f2542e00a0 : q11EdgeS003G016082F03AtanP4 = N3.frac (60184057271016246185503120284663574142492694473089875320100155255190026738563457748001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanP4_exact : (q11EdgeS003G016082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G016082F03AtanP4 = N3.frac (60184057271016246185503120284663574142492694473089875320100155255190026738563457748001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5abe20f2542e00a0
  have hBridge2 : q11EdgeS003G016082F03AtanP3 = N3.frac (21607827123765919214298411996235786447325417151024919174129720249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffc738ee9626cedc
  have hBridge3 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge10 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21607827123765919214298411996235786447325417151024919174129720249 : Int) * (2785289651120046094249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (60184057271016246185503120284663574142492694473089875320100155255190026738563457748001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F03AtanP3 * (q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (60184057271016246185503120284663574142492694473089875320100155255190026738563457748001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60184057271016246185503120284663574142492694473089875320100155255190026738563457748001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (60184057271016246185503120284663574142492694473089875320100155255190026738563457748001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F03AtanP3 * (q11EdgeS003G016082F03AtanDown ^ 2)) = q11EdgeS003G016082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03AtanDown ^ 2) 3 q11EdgeS003G016082F03AtanP3 q11EdgeS003G016082F03AtanP4 q11EdgeS003G016082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_562f9005b66633c8 : q11EdgeS003G016082F03AtanP5 = N3.frac (167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanP5_exact : (q11EdgeS003G016082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G016082F03AtanP5 = N3.frac (167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_562f9005b66633c8
  have hBridge2 : q11EdgeS003G016082F03AtanP4 = N3.frac (60184057271016246185503120284663574142492694473089875320100155255190026738563457748001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5abe20f2542e00a0
  have hBridge3 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge10 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60184057271016246185503120284663574142492694473089875320100155255190026738563457748001 : Int) * (2785289651120046094249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F03AtanP4 * (q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F03AtanP4 * (q11EdgeS003G016082F03AtanDown ^ 2)) = q11EdgeS003G016082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03AtanDown ^ 2) 4 q11EdgeS003G016082F03AtanP4 q11EdgeS003G016082F03AtanP5 q11EdgeS003G016082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ebf0875586d2e31 : q11EdgeS003G016082F03AtanP6 = N3.frac (466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanP6_exact : (q11EdgeS003G016082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G016082F03AtanP6 = N3.frac (466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ebf0875586d2e31
  have hBridge2 : q11EdgeS003G016082F03AtanP5 = N3.frac (167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_562f9005b66633c8
  have hBridge3 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52775843443 : Int) * (52775843443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2785289651120046094249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F03AtanDown ^ 2) = (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanDown) := pow_two q11EdgeS003G016082F03AtanDown
  have hBridge10 : (q11EdgeS003G016082F03AtanDown ^ 2) = N3.frac (2785289651120046094249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167630031879377713764793697182676721390932408389769005078465783282698447795218156068545370169334857337346249 : Int) * (2785289651120046094249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F03AtanP5 * (q11EdgeS003G016082F03AtanDown ^ 2)) = N3.frac (466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F03AtanP5 * (q11EdgeS003G016082F03AtanDown ^ 2)) = q11EdgeS003G016082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F03AtanDown ^ 2) 5 q11EdgeS003G016082F03AtanP5 q11EdgeS003G016082F03AtanP6 q11EdgeS003G016082F03AtanP5_exact hBridge19
def q11EdgeS003G016082F03AtanSeries : QI := ⟨((7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Rat) / (45045 * 2 ^ 520)), ((7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G016082F03AtanShifted : QI := ⟨((7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Rat) / (45045 * 2 ^ 520)), ((7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G016082F03AtanPositive : QI := ⟨((4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G016082F03AtanValue : QI := ⟨((418593364387 : Rat) / 274877906944), ((837186728775 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d6d76d5d8062178d : q11EdgeS003G016082F03AtanSeries.lo = N3.frac (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07a6f995643fbfc8 : q11EdgeS003G016082F03AtanSeries.hi = N3.frac (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanSeries_exact : atser q11EdgeS003G016082F03AtanRatio = q11EdgeS003G016082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082F03AtanRatio q11EdgeS003G016082F03AtanDown q11EdgeS003G016082F03AtanUp q11EdgeS003G016082F03AtanH0 q11EdgeS003G016082F03AtanP6 q11EdgeS003G016082F03AtanSeries
    q11EdgeS003G016082F03AtanDown_exact q11EdgeS003G016082F03AtanUp_exact q11EdgeS003G016082F03AtanH0_exact q11EdgeS003G016082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F03AtanDown = N3.frac (52775843443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082F03AtanUp = N3.frac (13193960861) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082F03AtanH0 = N3.frac (8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93425d472babd24f
  have hBridge7 : q11EdgeS003G016082F03AtanP6 = N3.frac (466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ebf0875586d2e31
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52775843443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52775843443 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G016082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (52775843443 : Int) * (8940633820171596243326924177239904231011331424303643485146035083737474932977433053724955000355278579111022414919713447772333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (471849490774567178733228683844744769548167332808035293866554043571514372374953924695401633080970191669814809085466584334054403514862519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanH0) = N3.frac (471849490774567178733228683844744769548167332808035293866554043571514372374953924695401633080970191669814809085466584334054403514862519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52775843443 : Int) * (466898193010554157075074784539015897358807137794723370397163957445897257058061323860093031171533084506952488516929135995000622001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (24640945938144603040466977626348059924296562701485248867574025749366987781159371189133590248524148946233813379008707336397408857412397389443 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanP6) = N3.frac (24640945938144603040466977626348059924296562701485248867574025749366987781159371189133590248524148946233813379008707336397408857412397389443) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24640945938144603040466977626348059924296562701485248867574025749366987781159371189133590248524148946233813379008707336397408857412397389443 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (24640945938144603040466977626348059924296562701485248867574025749366987781159371189133590248524148946233813379008707336397408857412397389443 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanP6) / (13 : Rat)) = N3.frac (24640945938144603040466977626348059924296562701485248867574025749366987781159371189133590248524148946233813379008707336397408857412397389443) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((471849490774567178733228683844744769548167332808035293866554043571514372374953924695401633080970191669814809085466584334054403514862519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (24640945938144603040466977626348059924296562701485248867574025749366987781159371189133590248524148946233813379008707336397408857412397389443 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanH0) - ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanP6) / (13 : Rat))) = N3.frac (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((471849490774567178733228683844744769548167332808035293866554043571514372374953924695401633080970191669814809085466584334054403514862519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (24640945938144603040466977626348059924296562701485248867574025749366987781159371189133590248524148946233813379008707336397408857412397389443 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7415603420802057527652441180881912383132223934110462927782895389854527022368565391688451416047791950813722664285821525600779261751607797432378523963488137245467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanH0) + ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanP6) / (13 : Rat))) = N3.frac (7415603420802057527652441180881912383132223934110462927782895389854527022368565391688451416047791950813722664285821525600779261751607797432378523963488137245467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13193960861 : Int) * 1099511627776 - (52775843443 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G016082F03AtanUp - q11EdgeS003G016082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7415603420802057527652441180881912383132223934110462927782895389854527022368565391688451416047791950813722664285821525600779261751607797432378523963488137245467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanH0) + ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F03AtanUp - q11EdgeS003G016082F03AtanDown)) = N3.frac (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G016082F03AtanSeries.lo = N3.frac (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6d76d5d8062178d
  have hBridge52 : q11EdgeS003G016082F03AtanSeries.hi = N3.frac (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07a6f995643fbfc8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanH0) - ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanP6) / (13 : Rat))) = q11EdgeS003G016082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanH0) + ((q11EdgeS003G016082F03AtanDown * q11EdgeS003G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F03AtanUp - q11EdgeS003G016082F03AtanDown)) = q11EdgeS003G016082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4a412a55c80655fe : q11EdgeS003G016082F03AtanShifted.lo = N3.frac (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90d48320c713a76c : q11EdgeS003G016082F03AtanShifted.hi = N3.frac (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanShifted_exact : atanS q11EdgeS003G016082F03AtanReduced = q11EdgeS003G016082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082F03AtanReduced q11EdgeS003G016082F03AtanRatio q11EdgeS003G016082F03AtanIndex q11EdgeS003G016082F03AtanSeries q11EdgeS003G016082F03AtanShifted
    q11EdgeS003G016082F03AtanIndex_exact q11EdgeS003G016082F03AtanRatio_exact q11EdgeS003G016082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F03AtanSeries.lo = N3.frac (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6d76d5d8062178d
  have hBridge5 : q11EdgeS003G016082F03AtanSeries.hi = N3.frac (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07a6f995643fbfc8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G016082F03AtanSeries.lo) = N3.frac (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G016082F03AtanSeries.hi) = N3.frac (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G016082F03AtanShifted.lo = N3.frac (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a412a55c80655fe
  have hBridge17 : q11EdgeS003G016082F03AtanShifted.hi = N3.frac (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90d48320c713a76c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G016082F03AtanSeries.lo) = q11EdgeS003G016082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G016082F03AtanSeries.hi) = q11EdgeS003G016082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G016082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_09b7679ed13fb564 : q11EdgeS003G016082F03AtanPositive.lo = N3.frac (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45a8d564474c93ec : q11EdgeS003G016082F03AtanPositive.hi = N3.frac (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F03AtanPositive_exact : atanP q11EdgeS003G016082F03AtanMagnitude = q11EdgeS003G016082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082F03AtanMagnitude q11EdgeS003G016082F03AtanReduced q11EdgeS003G016082F03AtanShifted q11EdgeS003G016082F03AtanPositive
    q11EdgeS003G016082F03AtanReduced_exact q11EdgeS003G016082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F03AtanMagnitude = N3.frac (465519799941017302389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (465519799941017302389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443175152134767302388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082F03AtanShifted.lo = N3.frac (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a412a55c80655fe
  have hBridge24 : q11EdgeS003G016082F03AtanShifted.hi = N3.frac (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90d48320c713a76c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7415603420942676691101425050944496430348257110352908531119239015344977747614890261663587758406111139226217660126715929713143023079933251496852064775109978223387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F03AtanShifted.hi) = N3.frac (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7415603420802057356890685829539813312696068983518407652407715868561752370080566948575226092613349610117942242013469328200452545221265956198335142095574228405477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F03AtanShifted.lo) = N3.frac (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082F03AtanPositive.lo = N3.frac (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09b7679ed13fb564
  have hBridge46 : q11EdgeS003G016082F03AtanPositive.hi = N3.frac (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45a8d564474c93ec
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F03AtanShifted.hi) = q11EdgeS003G016082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F03AtanShifted.lo) = q11EdgeS003G016082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082F03AtanValue_exact : atanI q11EdgeS003G016082F03AtanArgument = q11EdgeS003G016082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082F03AtanArgument q11EdgeS003G016082F03AtanMagnitude q11EdgeS003G016082F03AtanPositive q11EdgeS003G016082F03AtanValue
    q11EdgeS003G016082F03AtanMagnitude_exact q11EdgeS003G016082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F03AtanArgument = N3.frac (465519799941017302389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (465519799941017302389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465519799941017302389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F03AtanPositive.lo = N3.frac (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09b7679ed13fb564
  have hBridge10 : q11EdgeS003G016082F03AtanPositive.hi = N3.frac (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45a8d564474c93ec
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674373457548 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2029967079870031387419079338759641923894989015588175751886411561032830775134368714718313953518695291863615314294332703784198191118650989387323185843487258560112748749737951232 rfl
  have hInt13 : (4490833185227952262827528581016185457103426214459646791315424983871186910687425364288208544611882393941854834267588274641606561188108580879957969346759251756259945524798343057 : Int) * 1099511627776 < ((1674373457548 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 919030518783602823275803259112342152336983803692021316959085632484976162046602591776024072657711763313618499436186164188005635303537161214420484661781579839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G016082F03AtanPositive.lo) = N3.frac (1674373457548) 1099511627776 := root129_rdn_cert (1674373457548 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674373457550 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2029970677215884723212799321488930759632492290847101121781047816025518666316253755337963879748763349600675961944687439593548619061209760655496341718825428665878453218101428223 rfl
  have hInt17 : (4490833185230634363790812143636465558959287638535175017641247383573652222843144307490911899400340837989361684808650336954401652029883338902728323094187265374142740720586405999 : Int) * 1099511627776 ≤ (1674373457550 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 919026921437749487482083276383053316599480528433095947064449377492288270864717551156374146427643705576557851785831428378655207360978389946247328786443409734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G016082F03AtanPositive.hi) = N3.frac (1674373457550) 1099511627776 := root129_rup_cert (1674373457550 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082F03AtanValue.lo = N3.frac (418593364387) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G016082F03AtanValue.hi = N3.frac (837186728775) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674373457548 : Int) * 274877906944 = (418593364387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082F03AtanPositive.lo) = q11EdgeS003G016082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674373457550 : Int) * 549755813888 = (837186728775 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082F03AtanPositive.hi) = q11EdgeS003G016082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082F03 : EV := ⟨⟨((1360530469225 : Rat) / 274877906944), ((5442121876907 : Rat) / 1099511627776)⟩, ⟨((1946703596421 : Rat) / 1099511627776), ((973351798211 : Rat) / 549755813888)⟩, ⟨((418593364387 : Rat) / 274877906944), ((837186728775 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G016082F03AtU_exact : edge q11EdgeS003G016082F03U q11EdgeS003G016082Y = q11EdgeS003G016082F03 := by
  refine q11Edge082_exact q11EdgeS003G016082F03U q11EdgeS003G016082Y q11EdgeS003G016082F03LogArgument q11EdgeS003G016082F03AtanArgument q11EdgeS003G016082F03LogValue q11EdgeS003G016082F03AtanValue q11EdgeS003G016082F03
    q11EdgeS003G016082F03LogArgument_exact q11EdgeS003G016082F03AtanArgument_exact q11EdgeS003G016082F03LogValue_exact q11EdgeS003G016082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F03U = N3.frac (465519799941017302389) (79343669753721805000) := rfl
  have hBridge5 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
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
  have hInt17 : 0 < (79343669753721805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79343669753721804999 rfl
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (465519799941017302389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465519799941017302389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082F03LogValue.lo = N3.frac (1946703596421) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G016082F03LogValue.hi = N3.frac (973351798211) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1946703596421 : Int) * (1099511627776 : Int) = (1946703596421 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.lo) = N3.frac (1946703596421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (973351798211 : Int) * (549755813888 : Int) = (973351798211 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.hi) = N3.frac (973351798211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082F03AtanValue.lo = N3.frac (418593364387) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G016082F03AtanValue.hi = N3.frac (837186728775) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1946703596421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (847191968645 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.lo) - (1 : Rat)) = N3.frac (847191968645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (465519799941017302389 : Int) * (847191968645 : Int) * (17447857496927207769962971136000 : Int) = (78876927151051400658988834318581 : Int) * 79343669753721805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.lo) - (1 : Rat))) = N3.frac (78876927151051400658988834318581) (17447857496927207769962971136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (272622773389487621405671424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (418593364387 : Int) * (272622773389487621405671424 : Int) = (116916516265759830325234375 : Int) * 15868733950744361 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082F03AtanValue.lo) = N3.frac (116916516265759830325234375) (272622773389487621405671424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (272622773389487621405671424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((78876927151051400658988834318581 : Int) * 272622773389487621405671424 + (116916516265759830325234375 : Int) * 17447857496927207769962971136000) * (17447857496927207769962971136000 : Int) = (86359584192060029799803834318581 : Int) * 17447857496927207769962971136000 * 272622773389487621405671424 := rfl
  have hBridge57 : ((q11EdgeS003G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F03AtanValue.lo)) = N3.frac (86359584192060029799803834318581) (17447857496927207769962971136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((973351798211 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (423595984323 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.hi) - (1 : Rat)) = N3.frac (423595984323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (465519799941017302389 : Int) * (423595984323 : Int) * (43619643742318019424907427840000 : Int) = (197192317877861261547442594447647 : Int) * 79343669753721805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.hi) - (1 : Rat))) = N3.frac (197192317877861261547442594447647) (43619643742318019424907427840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (837186728775 : Int) * (545245546778975242811342848 : Int) = (233833032531798968748046875 : Int) * 15868733950744361 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082F03AtanValue.hi) = N3.frac (233833032531798968748046875) (545245546778975242811342848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((197192317877861261547442594447647 : Int) * 545245546778975242811342848 + (233833032531798968748046875 : Int) * 43619643742318019424907427840000) * (43619643742318019424907427840000 : Int) = (215898960480405179047286344447647 : Int) * 43619643742318019424907427840000 * 545245546778975242811342848 := rfl
  have hBridge77 : ((q11EdgeS003G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F03AtanValue.hi)) = N3.frac (215898960480405179047286344447647) (43619643742318019424907427840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17447857496927207769962971136000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5442121876900 : Int) * 17447857496927207769962971136000 ≤ (86359584192060029799803834318581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9209248142233354960361914105856 rfl
  have hInt80 : (86359584192060029799803834318581 : Int) * 1099511627776 < ((5442121876900 : Int)+1) * 17447857496927207769962971136000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8238609354693852809601057030143 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F03AtanValue.lo))) = N3.frac (5442121876900) 1099511627776 := root129_rdn_cert (5442121876900 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43619643742318019424907427840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5442121876907 : Int)-1) * 43619643742318019424907427840000 < (215898960480405179047286344447647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41795674480759537287415120003071 rfl
  have hInt84 : (215898960480405179047286344447647 : Int) * 1099511627776 ≤ (5442121876907 : Int) * 43619643742318019424907427840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1823969261558482137492307836928 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F03AtanValue.hi))) = N3.frac (5442121876907) 1099511627776 := root129_rup_cert (5442121876907 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082F03.g.lo = N3.frac (1360530469225) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5442121876900 : Int) * 274877906944 = (1360530469225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F03AtanValue.lo))) = q11EdgeS003G016082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082F03.g.hi = N3.frac (5442121876907) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5442121876907 : Int) * 1099511627776 = (5442121876907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F03AtanValue.hi))) = q11EdgeS003G016082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082F03.l.lo = N3.frac (1946703596421) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1946703596421 : Int) * 1099511627776 = (1946703596421 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.lo) = q11EdgeS003G016082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082F03.l.hi = N3.frac (973351798211) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (973351798211 : Int) * 549755813888 = (973351798211 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F03LogValue.hi) = q11EdgeS003G016082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082F03.a.lo = N3.frac (418593364387) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (418593364387 : Int) * 274877906944 = (418593364387 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G016082F03AtanValue.lo = q11EdgeS003G016082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082F03.a.hi = N3.frac (837186728775) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (837186728775 : Int) * 549755813888 = (837186728775 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G016082F03AtanValue.hi = q11EdgeS003G016082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082F03_exact : edge (q11EdgeS003G016082X + frequencyEdge 3) q11EdgeS003G016082Y = q11EdgeS003G016082F03 := by
  rw [q11EdgeS003G016082F03U_exact]
  exact q11EdgeS003G016082F03AtU_exact

end Li2Lean.P0.Q11Data
end
