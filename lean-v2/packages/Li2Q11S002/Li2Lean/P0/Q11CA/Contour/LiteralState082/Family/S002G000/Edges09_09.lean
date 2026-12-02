/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G000.Coordinates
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
def q11EdgeS002G000082F00U : Rat := ((227166944640247304181 : Rat) / 78423583877207845000)
def q11EdgeS002G000082F00LogArgument : Rat := ((51727149152065313084715558739037940080761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082F00AtanArgument : Rat := ((227166944640247304181 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082F00U_exact : q11EdgeS002G000082X + frequencyEdge 0 = q11EdgeS002G000082F00U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 2 + (1 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (227166944640247304181 : Int) * 78423583877207845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G000082X + frequencyEdge 0) = N3.frac (227166944640247304181) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082F00U = N3.frac (227166944640247304181) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227166944640247304181 : Int) * 78423583877207845000 = (227166944640247304181 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X + frequencyEdge 0) = q11EdgeS002G000082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082F00LogArgument_exact : q11EdgeS002G000082F00U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082F00LogArgument := by
  have hBridge1 : q11EdgeS002G000082F00U = N3.frac (227166944640247304181) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227166944640247304181 : Int) * (227166944640247304181 : Int) * (6150258508145454250710873329544025000000 : Int) = (51604820737185183399988996239037940080761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082F00U * q11EdgeS002G000082F00U) = N3.frac (51604820737185183399988996239037940080761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00U ^ 2) = (q11EdgeS002G000082F00U * q11EdgeS002G000082F00U) := pow_two q11EdgeS002G000082F00U
  have hBridge8 : (q11EdgeS002G000082F00U ^ 2) = N3.frac (51604820737185183399988996239037940080761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt10 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212043533750000 : Int) * (2212043533750000 : Int) * (246010340325818170028434933181761 : Int) = (4893136595205187389062500000000 : Int) * 15684716775441569 * 15684716775441569 := rfl
  have hBridge14 : (q11EdgeS002G000082Y * q11EdgeS002G000082Y) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G000082Y ^ 2) = (q11EdgeS002G000082Y * q11EdgeS002G000082Y) := pow_two q11EdgeS002G000082Y
  have hBridge16 : (q11EdgeS002G000082Y ^ 2) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := hBridge15.trans hBridge14
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((51604820737185183399988996239037940080761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (51727149152065313084715558739037940080761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082F00U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (51727149152065313084715558739037940080761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082F00LogArgument = N3.frac (51727149152065313084715558739037940080761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51727149152065313084715558739037940080761 : Int) * 6150258508145454250710873329544025000000 = (51727149152065313084715558739037940080761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082F00U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082F00AtanArgument_exact : q11EdgeS002G000082F00U / q11EdgeS002G000082Y = q11EdgeS002G000082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G000082F00U = N3.frac (227166944640247304181) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227166944640247304181 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (227166944640247304181 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082F00U / q11EdgeS002G000082Y) = N3.frac (227166944640247304181) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082F00AtanArgument = N3.frac (227166944640247304181) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227166944640247304181 : Int) * 11060217668750000000 = (227166944640247304181 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082F00U / q11EdgeS002G000082Y) = q11EdgeS002G000082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082F00LogK : Int := 3
def q11EdgeS002G000082F00LogDown : Rat := ((1155939256233 : Rat) / 1099511627776)
def q11EdgeS002G000082F00LogUp : Rat := ((577969628117 : Rat) / 549755813888)
def q11EdgeS002G000082F00LogY : Rat := ((56427628457 : Rat) / 2255450884009)
theorem q11EdgeS002G000082F00LogK_exact : logRed q11EdgeS002G000082F00LogArgument = q11EdgeS002G000082F00LogK := by
  have hBridge1 : q11EdgeS002G000082F00LogArgument = N3.frac (51727149152065313084715558739037940080761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1494999277583997815160212557944189280841 : Int) * 51727149152065313084715558739037940080761 + (-12573788648297974469671823080820463011602 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082F00LogArgument.num = (51727149152065313084715558739037940080761 : Int) ∧ q11EdgeS002G000082F00LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (1494999277583997815160212557944189280841) (-12573788648297974469671823080820463011602) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51727149152065313084715558739037940080761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51727149152065313084715558739037940080761 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51727149152065313084715558739037940080761 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6150258508145454250710873329544025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6150258508145454250710873329544025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6150258508145454250710873329544025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49202068065163634005686986636352200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51727149152065313084715558739037940080761 : Int) * 1 * (49202068065163634005686986636352200000000 : Int) = (51727149152065313084715558739037940080761 : Int) * 6150258508145454250710873329544025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082F00LogArgument / pow2z (3 : Int)) = N3.frac (51727149152065313084715558739037940080761) (49202068065163634005686986636352200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49202068065163634005686986636352200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49202068065163634005686986636352199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51727149152065313084715558739037940080761 : Int) * 3 ≤ (4 : Int) * 49202068065163634005686986636352200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41626824804458596768601270328294979757717 rfl
  have hBridge42 : (q11EdgeS002G000082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49202068065163634005686986636352200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49202068065163634005686986636352199999999 rfl
  have hInt45 : (2 : Int) * 49202068065163634005686986636352200000000 ≤ (51727149152065313084715558739037940080761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56777311325868671242772702944409420242283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G000082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G000082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51727149152065313084715558739037940080761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G000082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G000082F00LogDown_exact : rdn (q11EdgeS002G000082F00LogArgument / pow2z q11EdgeS002G000082F00LogK) = q11EdgeS002G000082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogArgument = N3.frac (51727149152065313084715558739037940080761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49202068065163634005686986636352200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51727149152065313084715558739037940080761 : Int) * 1 * (49202068065163634005686986636352200000000 : Int) = (51727149152065313084715558739037940080761 : Int) * 6150258508145454250710873329544025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F00LogArgument / pow2z q11EdgeS002G000082F00LogK) = N3.frac (51727149152065313084715558739037940080761) (49202068065163634005686986636352200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49202068065163634005686986636352200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1155939256233 : Int) * 49202068065163634005686986636352200000000 ≤ (51727149152065313084715558739037940080761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28578072069433950480974986186217410817536 rfl
  have hInt18 : (51727149152065313084715558739037940080761 : Int) * 1099511627776 < ((1155939256233 : Int)+1) * 49202068065163634005686986636352200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20623995995729683524712000450134789182463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082F00LogArgument / pow2z q11EdgeS002G000082F00LogK)) = N3.frac (1155939256233) 1099511627776 := root129_rdn_cert (1155939256233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F00LogDown = N3.frac (1155939256233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155939256233 : Int) * 1099511627776 = (1155939256233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082F00LogArgument / pow2z q11EdgeS002G000082F00LogK)) = q11EdgeS002G000082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F00LogUp_exact : rup (q11EdgeS002G000082F00LogArgument / pow2z q11EdgeS002G000082F00LogK) = q11EdgeS002G000082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogArgument = N3.frac (51727149152065313084715558739037940080761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49202068065163634005686986636352200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51727149152065313084715558739037940080761 : Int) * 1 * (49202068065163634005686986636352200000000 : Int) = (51727149152065313084715558739037940080761 : Int) * 6150258508145454250710873329544025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F00LogArgument / pow2z q11EdgeS002G000082F00LogK) = N3.frac (51727149152065313084715558739037940080761) (49202068065163634005686986636352200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49202068065163634005686986636352200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1155939256234 : Int)-1) * 49202068065163634005686986636352200000000 < (51727149152065313084715558739037940080761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28578072069433950480974986186217410817535 rfl
  have hInt18 : (51727149152065313084715558739037940080761 : Int) * 1099511627776 ≤ (1155939256234 : Int) * 49202068065163634005686986636352200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20623995995729683524712000450134789182464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082F00LogArgument / pow2z q11EdgeS002G000082F00LogK)) = N3.frac (1155939256234) 1099511627776 := root129_rup_cert (1155939256234 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F00LogUp = N3.frac (577969628117) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155939256234 : Int) * 549755813888 = (577969628117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082F00LogArgument / pow2z q11EdgeS002G000082F00LogK)) = q11EdgeS002G000082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F00LogY_exact : logCoordinate q11EdgeS002G000082F00LogDown = q11EdgeS002G000082F00LogY := by
  have hBridge1 : q11EdgeS002G000082F00LogDown = N3.frac (1155939256233) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1155939256233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56427628457 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082F00LogDown - (1 : Rat)) = N3.frac (56427628457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1155939256233 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255450884009 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082F00LogDown + (1 : Rat)) = N3.frac (2255450884009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56427628457 : Int) * 1099511627776 * (2255450884009 : Int) = (56427628457 : Int) * 1099511627776 * (2255450884009 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082F00LogDown - (1 : Rat)) / (q11EdgeS002G000082F00LogDown + (1 : Rat))) = N3.frac (56427628457) (2255450884009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082F00LogDown = ((q11EdgeS002G000082F00LogDown - (1 : Rat)) / (q11EdgeS002G000082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082F00LogDown = N3.frac (56427628457) (2255450884009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt23 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56427628457 : Int) * 2255450884009 = (56427628457 : Int) * 2255450884009 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082F00LogDown = q11EdgeS002G000082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082F00LogH0 : Rat := ((11806675178521305244822521190322243426927597852807208549310013651665167778415797044055090875483046379491490479710980528678223148 : Rat) / 11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465)
def q11EdgeS002G000082F00LogH1 : Rat := ((773770411735892025812556974261777217157847925175153621724622289783256412787166265587138755381216303267 : Rat) / 2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265)
def q11EdgeS002G000082F00LogH2 : Rat := ((91269925550132579062469705301659323098628635189526213929700080768919787944288 : Rat) / 456145593170930976312163547597998841795171360750773675670884943946106721083065)
def q11EdgeS002G000082F00LogH3 : Rat := ((2563186298594464168521930896948931652594227873387215 : Rat) / 17933569119292453037699200537738780670868290869138773)
def q11EdgeS002G000082F00LogH4 : Rat := ((55986302287226306416840532 : Rat) / 503618810327520977619296019)
def q11EdgeS002G000082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F00LogP1 : Rat := ((3184077253281236200849 : Rat) / 5087058690176979571912081)
def q11EdgeS002G000082F00LogP2 : Rat := ((10138347954862981588765974176261979068320801 : Rat) / 25878166117305127038526984902941963450026393750561)
def q11EdgeS002G000082F00LogP3 : Rat := ((32281283108929560870258432591394356755694756644140155683200560049 : Rat) / 131643749832880512644203044039826505568592023304696587495204890027736427441)
def q11EdgeS002G000082F00LogP4 : Rat := ((102786099253874401366355104571993986677183863707487016058865155531508186918089849281601 : Rat) / 669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721)
def q11EdgeS002G000082F00LogP5 : Rat := ((327278880587768925563851278172210238052071893547226364845218910955573032037228923111727886686041477196279249 : Rat) / 3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401)
def q11EdgeS002G000082F00LogP6 : Rat := ((1042081239158860974902726722625786244357322233883427543119775901189550723328855446987648766588428102162660846862340441267254882401 : Rat) / 17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481)
theorem q11EdgeS002G000082F00LogH6_exact : hsum (q11EdgeS002G000082F00LogY ^ 2) 6 0 = q11EdgeS002G000082F00LogH6 := by
  have hBridge1 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt2 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge6 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge8 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082F00LogH5_exact : hsum (q11EdgeS002G000082F00LogY ^ 2) 5 1 = q11EdgeS002G000082F00LogH5 := by
  have hBridge1 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt2 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge6 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge8 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3184077253281236200849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5087058690176979571912081 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH6)) = q11EdgeS002G000082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 5 0 q11EdgeS002G000082F00LogH6 q11EdgeS002G000082F00LogH5 q11EdgeS002G000082F00LogH6_exact hBridge32
theorem q11EdgeS002G000082F00LogH4_exact : hsum (q11EdgeS002G000082F00LogY ^ 2) 4 2 = q11EdgeS002G000082F00LogH4 := by
  have hBridge1 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt2 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge6 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge8 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogH4 = N3.frac (55986302287226306416840532) (503618810327520977619296019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55957645591946775291032891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3184077253281236200849 : Int) * (1 : Int) * (55957645591946775291032891 : Int) = (3184077253281236200849 : Int) * 5087058690176979571912081 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH5) = N3.frac (3184077253281236200849) (55957645591946775291032891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55957645591946775291032891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503618810327520977619296019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55957645591946775291032891 + (3184077253281236200849 : Int) * 9) * (503618810327520977619296019 : Int) = (55986302287226306416840532 : Int) * 9 * 55957645591946775291032891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH5)) = N3.frac (55986302287226306416840532) (503618810327520977619296019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503618810327520977619296019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503618810327520977619296019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55986302287226306416840532 : Int) * 503618810327520977619296019 = (55986302287226306416840532 : Int) * 503618810327520977619296019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH5)) = q11EdgeS002G000082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 4 1 q11EdgeS002G000082F00LogH5 q11EdgeS002G000082F00LogH4 q11EdgeS002G000082F00LogH5_exact hBridge32
theorem q11EdgeS002G000082F00LogH3_exact : hsum (q11EdgeS002G000082F00LogY ^ 2) 3 3 = q11EdgeS002G000082F00LogH3 := by
  have hBridge1 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt2 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge6 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge8 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogH3 = N3.frac (2563186298594464168521930896948931652594227873387215) (17933569119292453037699200537738780670868290869138773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F00LogH4 = N3.frac (55986302287226306416840532) (503618810327520977619296019) := rfl
  have hInt19 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503618810327520977619296019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2561938445613207576814171505391254381552612981305539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3184077253281236200849 : Int) * (55986302287226306416840532 : Int) * (2561938445613207576814171505391254381552612981305539 : Int) = (178264711608084529679913079668181577373556011668 : Int) * 5087058690176979571912081 * 503618810327520977619296019 := rfl
  have hBridge23 : ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH4) = N3.frac (178264711608084529679913079668181577373556011668) (2561938445613207576814171505391254381552612981305539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2561938445613207576814171505391254381552612981305539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17933569119292453037699200537738780670868290869138773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2561938445613207576814171505391254381552612981305539 + (178264711608084529679913079668181577373556011668 : Int) * 7) * (17933569119292453037699200537738780670868290869138773 : Int) = (2563186298594464168521930896948931652594227873387215 : Int) * 7 * 2561938445613207576814171505391254381552612981305539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH4)) = N3.frac (2563186298594464168521930896948931652594227873387215) (17933569119292453037699200537738780670868290869138773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17933569119292453037699200537738780670868290869138773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17933569119292453037699200537738780670868290869138773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2563186298594464168521930896948931652594227873387215 : Int) * 17933569119292453037699200537738780670868290869138773 = (2563186298594464168521930896948931652594227873387215 : Int) * 17933569119292453037699200537738780670868290869138773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH4)) = q11EdgeS002G000082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 3 2 q11EdgeS002G000082F00LogH4 q11EdgeS002G000082F00LogH3 q11EdgeS002G000082F00LogH4_exact hBridge32
theorem q11EdgeS002G000082F00LogH2_exact : hsum (q11EdgeS002G000082F00LogY ^ 2) 2 4 = q11EdgeS002G000082F00LogH2 := by
  have hBridge1 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt2 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge6 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge8 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogH2 = N3.frac (91269925550132579062469705301659323098628635189526213929700080768919787944288) (456145593170930976312163547597998841795171360750773675670884943946106721083065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F00LogH3 = N3.frac (2563186298594464168521930896948931652594227873387215) (17933569119292453037699200537738780670868290869138773) := rfl
  have hInt19 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17933569119292453037699200537738780670868290869138773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91229118634186195262432709519599768359034272150154735134176988789221344216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3184077253281236200849 : Int) * (2563186298594464168521930896948931652594227873387215 : Int) * (91229118634186195262432709519599768359034272150154735134176988789221344216613 : Int) = (8161383189276760007399156411910947918872607874295759104618395939688745535 : Int) * 5087058690176979571912081 * 17933569119292453037699200537738780670868290869138773 := rfl
  have hBridge23 : ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH3) = N3.frac (8161383189276760007399156411910947918872607874295759104618395939688745535) (91229118634186195262432709519599768359034272150154735134176988789221344216613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91229118634186195262432709519599768359034272150154735134176988789221344216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456145593170930976312163547597998841795171360750773675670884943946106721083065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91229118634186195262432709519599768359034272150154735134176988789221344216613 + (8161383189276760007399156411910947918872607874295759104618395939688745535 : Int) * 5) * (456145593170930976312163547597998841795171360750773675670884943946106721083065 : Int) = (91269925550132579062469705301659323098628635189526213929700080768919787944288 : Int) * 5 * 91229118634186195262432709519599768359034272150154735134176988789221344216613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH3)) = N3.frac (91269925550132579062469705301659323098628635189526213929700080768919787944288) (456145593170930976312163547597998841795171360750773675670884943946106721083065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456145593170930976312163547597998841795171360750773675670884943946106721083065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456145593170930976312163547597998841795171360750773675670884943946106721083065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91269925550132579062469705301659323098628635189526213929700080768919787944288 : Int) * 456145593170930976312163547597998841795171360750773675670884943946106721083065 = (91269925550132579062469705301659323098628635189526213929700080768919787944288 : Int) * 456145593170930976312163547597998841795171360750773675670884943946106721083065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH3)) = q11EdgeS002G000082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 2 3 q11EdgeS002G000082F00LogH3 q11EdgeS002G000082F00LogH2 q11EdgeS002G000082F00LogH3_exact hBridge32
theorem q11EdgeS002G000082F00LogH1_exact : hsum (q11EdgeS002G000082F00LogY ^ 2) 1 5 = q11EdgeS002G000082F00LogH1 := by
  have hBridge1 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt2 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge6 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge8 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogH1 = N3.frac (773770411735892025812556974261777217157847925175153621724622289783256412787166265587138755381216303267) (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F00LogH2 = N3.frac (91269925550132579062469705301659323098628635189526213929700080768919787944288) (456145593170930976312163547597998841795171360750773675670884943946106721083065) := rfl
  have hInt19 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456145593170930976312163547597998841795171360750773675670884943946106721083065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3184077253281236200849 : Int) * (91269925550132579062469705301659323098628635189526213929700080768919787944288 : Int) * (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 : Int) = (290610493852849063240524217476418055991916214325345069503394111770463919656450499919934268790300512 : Int) * 5087058690176979571912081 * 456145593170930976312163547597998841795171360750773675670884943946106721083065 := rfl
  have hBridge23 : ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH2) = N3.frac (290610493852849063240524217476418055991916214325345069503394111770463919656450499919934268790300512) (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 + (290610493852849063240524217476418055991916214325345069503394111770463919656450499919934268790300512 : Int) * 3) * (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 : Int) = (773770411735892025812556974261777217157847925175153621724622289783256412787166265587138755381216303267 : Int) * 3 * 2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH2)) = N3.frac (773770411735892025812556974261777217157847925175153621724622289783256412787166265587138755381216303267) (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (773770411735892025812556974261777217157847925175153621724622289783256412787166265587138755381216303267 : Int) * 2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 = (773770411735892025812556974261777217157847925175153621724622289783256412787166265587138755381216303267 : Int) * 2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH2)) = q11EdgeS002G000082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 1 4 q11EdgeS002G000082F00LogH2 q11EdgeS002G000082F00LogH1 q11EdgeS002G000082F00LogH2_exact hBridge32
theorem q11EdgeS002G000082F00LogH0_exact : hsum (q11EdgeS002G000082F00LogY ^ 2) 0 6 = q11EdgeS002G000082F00LogH0 := by
  have hBridge1 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt2 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge6 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge8 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F00LogH0 = N3.frac (11806675178521305244822521190322243426927597852807208549310013651665167778415797044055090875483046379491490479710980528678223148) (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F00LogH1 = N3.frac (773770411735892025812556974261777217157847925175153621724622289783256412787166265587138755381216303267) (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265) := rfl
  have hInt19 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3184077253281236200849 : Int) * (773770411735892025812556974261777217157847925175153621724622289783256412787166265587138755381216303267 : Int) * (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 : Int) = (2463744767270310293979820260027029070145685789931749495735093890379416688280140617768843944122284006624827913378511306873683 : Int) * 5087058690176979571912081 * 2320439403726117530247949350132902397305568026882484829965356687014457846602529445261656463337278008265 := rfl
  have hBridge23 : ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH1) = N3.frac (2463744767270310293979820260027029070145685789931749495735093890379416688280140617768843944122284006624827913378511306873683) (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 + (2463744767270310293979820260027029070145685789931749495735093890379416688280140617768843944122284006624827913378511306873683 : Int) * 1) * (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 : Int) = (11806675178521305244822521190322243426927597852807208549310013651665167778415797044055090875483046379491490479710980528678223148 : Int) * 1 * 11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH1)) = N3.frac (11806675178521305244822521190322243426927597852807208549310013651665167778415797044055090875483046379491490479710980528678223148) (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11806675178521305244822521190322243426927597852807208549310013651665167778415797044055090875483046379491490479710980528678223148 : Int) * 11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 = (11806675178521305244822521190322243426927597852807208549310013651665167778415797044055090875483046379491490479710980528678223148 : Int) * 11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F00LogY ^ 2) * q11EdgeS002G000082F00LogH1)) = q11EdgeS002G000082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 0 5 q11EdgeS002G000082F00LogH1 q11EdgeS002G000082F00LogH0 q11EdgeS002G000082F00LogH1_exact hBridge32
theorem q11EdgeS002G000082F00LogP0_exact : (q11EdgeS002G000082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F00LogP0 := by
  have hBridge1 : q11EdgeS002G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082F00LogP1_exact : (q11EdgeS002G000082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F00LogP1 := by
  have hBridge1 : q11EdgeS002G000082F00LogP1 = N3.frac (3184077253281236200849) (5087058690176979571912081) := rfl
  have hBridge2 : q11EdgeS002G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt4 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge8 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge10 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3184077253281236200849 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 1 * 5087058690176979571912081 := rfl
  have hBridge15 : (q11EdgeS002G000082F00LogP0 * (q11EdgeS002G000082F00LogY ^ 2)) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3184077253281236200849 : Int) * 5087058690176979571912081 = (3184077253281236200849 : Int) * 5087058690176979571912081 := rfl
  have hBridge19 : (q11EdgeS002G000082F00LogP0 * (q11EdgeS002G000082F00LogY ^ 2)) = q11EdgeS002G000082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 0 q11EdgeS002G000082F00LogP0 q11EdgeS002G000082F00LogP1 q11EdgeS002G000082F00LogP0_exact hBridge19
theorem q11EdgeS002G000082F00LogP2_exact : (q11EdgeS002G000082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F00LogP2 := by
  have hBridge1 : q11EdgeS002G000082F00LogP2 = N3.frac (10138347954862981588765974176261979068320801) (25878166117305127038526984902941963450026393750561) := rfl
  have hBridge2 : q11EdgeS002G000082F00LogP1 = N3.frac (3184077253281236200849) (5087058690176979571912081) := rfl
  have hBridge3 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt4 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge8 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge10 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge9.trans hBridge8
  have hInt11 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25878166117305127038526984902941963450026393750561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3184077253281236200849 : Int) * (3184077253281236200849 : Int) * (25878166117305127038526984902941963450026393750561 : Int) = (10138347954862981588765974176261979068320801 : Int) * 5087058690176979571912081 * 5087058690176979571912081 := rfl
  have hBridge15 : (q11EdgeS002G000082F00LogP1 * (q11EdgeS002G000082F00LogY ^ 2)) = N3.frac (10138347954862981588765974176261979068320801) (25878166117305127038526984902941963450026393750561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25878166117305127038526984902941963450026393750561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25878166117305127038526984902941963450026393750561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10138347954862981588765974176261979068320801 : Int) * 25878166117305127038526984902941963450026393750561 = (10138347954862981588765974176261979068320801 : Int) * 25878166117305127038526984902941963450026393750561 := rfl
  have hBridge19 : (q11EdgeS002G000082F00LogP1 * (q11EdgeS002G000082F00LogY ^ 2)) = q11EdgeS002G000082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 1 q11EdgeS002G000082F00LogP1 q11EdgeS002G000082F00LogP2 q11EdgeS002G000082F00LogP1_exact hBridge19
theorem q11EdgeS002G000082F00LogP3_exact : (q11EdgeS002G000082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F00LogP3 := by
  have hBridge1 : q11EdgeS002G000082F00LogP3 = N3.frac (32281283108929560870258432591394356755694756644140155683200560049) (131643749832880512644203044039826505568592023304696587495204890027736427441) := rfl
  have hBridge2 : q11EdgeS002G000082F00LogP2 = N3.frac (10138347954862981588765974176261979068320801) (25878166117305127038526984902941963450026393750561) := rfl
  have hBridge3 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt4 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge8 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge10 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge9.trans hBridge8
  have hInt11 : (25878166117305127038526984902941963450026393750561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131643749832880512644203044039826505568592023304696587495204890027736427441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10138347954862981588765974176261979068320801 : Int) * (3184077253281236200849 : Int) * (131643749832880512644203044039826505568592023304696587495204890027736427441 : Int) = (32281283108929560870258432591394356755694756644140155683200560049 : Int) * 25878166117305127038526984902941963450026393750561 * 5087058690176979571912081 := rfl
  have hBridge15 : (q11EdgeS002G000082F00LogP2 * (q11EdgeS002G000082F00LogY ^ 2)) = N3.frac (32281283108929560870258432591394356755694756644140155683200560049) (131643749832880512644203044039826505568592023304696587495204890027736427441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131643749832880512644203044039826505568592023304696587495204890027736427441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131643749832880512644203044039826505568592023304696587495204890027736427441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32281283108929560870258432591394356755694756644140155683200560049 : Int) * 131643749832880512644203044039826505568592023304696587495204890027736427441 = (32281283108929560870258432591394356755694756644140155683200560049 : Int) * 131643749832880512644203044039826505568592023304696587495204890027736427441 := rfl
  have hBridge19 : (q11EdgeS002G000082F00LogP2 * (q11EdgeS002G000082F00LogY ^ 2)) = q11EdgeS002G000082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 2 q11EdgeS002G000082F00LogP2 q11EdgeS002G000082F00LogP3 q11EdgeS002G000082F00LogP2_exact hBridge19
theorem q11EdgeS002G000082F00LogP4_exact : (q11EdgeS002G000082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F00LogP4 := by
  have hBridge1 : q11EdgeS002G000082F00LogP4 = N3.frac (102786099253874401366355104571993986677183863707487016058865155531508186918089849281601) (669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721) := rfl
  have hBridge2 : q11EdgeS002G000082F00LogP3 = N3.frac (32281283108929560870258432591394356755694756644140155683200560049) (131643749832880512644203044039826505568592023304696587495204890027736427441) := rfl
  have hBridge3 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt4 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge8 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge10 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge9.trans hBridge8
  have hInt11 : (131643749832880512644203044039826505568592023304696587495204890027736427441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32281283108929560870258432591394356755694756644140155683200560049 : Int) * (3184077253281236200849 : Int) * (669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721 : Int) = (102786099253874401366355104571993986677183863707487016058865155531508186918089849281601 : Int) * 131643749832880512644203044039826505568592023304696587495204890027736427441 * 5087058690176979571912081 := rfl
  have hBridge15 : (q11EdgeS002G000082F00LogP3 * (q11EdgeS002G000082F00LogY ^ 2)) = N3.frac (102786099253874401366355104571993986677183863707487016058865155531508186918089849281601) (669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102786099253874401366355104571993986677183863707487016058865155531508186918089849281601 : Int) * 669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721 = (102786099253874401366355104571993986677183863707487016058865155531508186918089849281601 : Int) * 669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721 := rfl
  have hBridge19 : (q11EdgeS002G000082F00LogP3 * (q11EdgeS002G000082F00LogY ^ 2)) = q11EdgeS002G000082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 3 q11EdgeS002G000082F00LogP3 q11EdgeS002G000082F00LogP4 q11EdgeS002G000082F00LogP3_exact hBridge19
theorem q11EdgeS002G000082F00LogP5_exact : (q11EdgeS002G000082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F00LogP5 := by
  have hBridge1 : q11EdgeS002G000082F00LogP5 = N3.frac (327278880587768925563851278172210238052071893547226364845218910955573032037228923111727886686041477196279249) (3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401) := rfl
  have hBridge2 : q11EdgeS002G000082F00LogP4 = N3.frac (102786099253874401366355104571993986677183863707487016058865155531508186918089849281601) (669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721) := rfl
  have hBridge3 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt4 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge8 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge10 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge9.trans hBridge8
  have hInt11 : (669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102786099253874401366355104571993986677183863707487016058865155531508186918089849281601 : Int) * (3184077253281236200849 : Int) * (3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401 : Int) = (327278880587768925563851278172210238052071893547226364845218910955573032037228923111727886686041477196279249 : Int) * 669679481594839114068672251120606752469139401697686819614821554693927228456718454620968676287814721 * 5087058690176979571912081 := rfl
  have hBridge15 : (q11EdgeS002G000082F00LogP4 * (q11EdgeS002G000082F00LogY ^ 2)) = N3.frac (327278880587768925563851278172210238052071893547226364845218910955573032037228923111727886686041477196279249) (3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (327278880587768925563851278172210238052071893547226364845218910955573032037228923111727886686041477196279249 : Int) * 3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401 = (327278880587768925563851278172210238052071893547226364845218910955573032037228923111727886686041477196279249 : Int) * 3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401 := rfl
  have hBridge19 : (q11EdgeS002G000082F00LogP4 * (q11EdgeS002G000082F00LogY ^ 2)) = q11EdgeS002G000082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 4 q11EdgeS002G000082F00LogP4 q11EdgeS002G000082F00LogP5 q11EdgeS002G000082F00LogP4_exact hBridge19
theorem q11EdgeS002G000082F00LogP6_exact : (q11EdgeS002G000082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F00LogP6 := by
  have hBridge1 : q11EdgeS002G000082F00LogP6 = N3.frac (1042081239158860974902726722625786244357322233883427543119775901189550723328855446987648766588428102162660846862340441267254882401) (17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481) := rfl
  have hBridge2 : q11EdgeS002G000082F00LogP5 = N3.frac (327278880587768925563851278172210238052071893547226364845218910955573032037228923111727886686041477196279249) (3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401) := rfl
  have hBridge3 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hInt4 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge8 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge10 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge9.trans hBridge8
  have hInt11 : (3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (327278880587768925563851278172210238052071893547226364845218910955573032037228923111727886686041477196279249 : Int) * (3184077253281236200849 : Int) * (17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481 : Int) = (1042081239158860974902726722625786244357322233883427543119775901189550723328855446987648766588428102162660846862340441267254882401 : Int) * 3406698826480240962345899385299340951762612458013644098070498862272666193860755239087250225552359046315978543087331029544401 * 5087058690176979571912081 := rfl
  have hBridge15 : (q11EdgeS002G000082F00LogP5 * (q11EdgeS002G000082F00LogY ^ 2)) = N3.frac (1042081239158860974902726722625786244357322233883427543119775901189550723328855446987648766588428102162660846862340441267254882401) (17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1042081239158860974902726722625786244357322233883427543119775901189550723328855446987648766588428102162660846862340441267254882401 : Int) * 17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481 = (1042081239158860974902726722625786244357322233883427543119775901189550723328855446987648766588428102162660846862340441267254882401 : Int) * 17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481 := rfl
  have hBridge19 : (q11EdgeS002G000082F00LogP5 * (q11EdgeS002G000082F00LogY ^ 2)) = q11EdgeS002G000082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00LogY ^ 2) 5 q11EdgeS002G000082F00LogP5 q11EdgeS002G000082F00LogP6 q11EdgeS002G000082F00LogP5_exact hBridge19
def q11EdgeS002G000082F00LogPositive : QI := ⟨((1170698770107 : Rat) / 549755813888), ((292674692527 : Rat) / 137438953472)⟩
theorem q11EdgeS002G000082F00LogPositive_exact : logPos q11EdgeS002G000082F00LogArgument q11EdgeS002G000082F00LogK = q11EdgeS002G000082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082F00LogArgument q11EdgeS002G000082F00LogK q11EdgeS002G000082F00LogDown q11EdgeS002G000082F00LogUp q11EdgeS002G000082F00LogY q11EdgeS002G000082F00LogH0 q11EdgeS002G000082F00LogP6 q11EdgeS002G000082F00LogPositive
    q11EdgeS002G000082F00LogDown_exact q11EdgeS002G000082F00LogUp_exact q11EdgeS002G000082F00LogY_exact q11EdgeS002G000082F00LogH0_exact q11EdgeS002G000082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F00LogDown = N3.frac (1155939256233) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082F00LogUp = N3.frac (577969628117) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082F00LogY = N3.frac (56427628457) (2255450884009) := rfl
  have hBridge7 : q11EdgeS002G000082F00LogH0 = N3.frac (11806675178521305244822521190322243426927597852807208549310013651665167778415797044055090875483046379491490479710980528678223148) (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465) := rfl
  have hBridge8 : q11EdgeS002G000082F00LogP6 = N3.frac (1042081239158860974902726722625786244357322233883427543119775901189550723328855446987648766588428102162660846862340441267254882401) (17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1155939256233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155939256232 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2255450884009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255450884008 rfl
  have hInt15 : (0 : Int) * 2255450884009 ≤ (56427628457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56427628457 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G000082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56427628457 : Int) * (11806675178521305244822521190322243426927597852807208549310013651665167778415797044055090875483046379491490479710980528678223148 : Int) * (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 : Int) = (666222680286084359013530648633512936197380920677716138471779414045759906769014699661459528561128191504444849382283906015416209102280922636 : Int) * 2255450884009 * 11804211433754034934528541370062216397857452167017276799814278557774788361727516903437322031538924095484865651797602017371349465 := rfl
  have hBridge21 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0) = N3.frac (666222680286084359013530648633512936197380920677716138471779414045759906769014699661459528561128191504444849382283906015416209102280922636) (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (666222680286084359013530648633512936197380920677716138471779414045759906769014699661459528561128191504444849382283906015416209102280922636 : Int) * (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 : Int) = (1332445360572168718027061297267025872394761841355432276943558828091519813538029399322919057122256383008889698764567812030832418204561845272 : Int) * 1 * 26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) = N3.frac (1332445360572168718027061297267025872394761841355432276943558828091519813538029399322919057122256383008889698764567812030832418204561845272) (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39087137196525324880931288381542169598428166184086769480366931456413119462186101612014852929275389819867263547125531348273007798175995353735559811457482867480329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56427628457 : Int) * (1042081239158860974902726722625786244357322233883427543119775901189550723328855446987648766588428102162660846862340441267254882401 : Int) * (39087137196525324880931288381542169598428166184086769480366931456413119462186101612014852929275389819867263547125531348273007798175995353735559811457482867480329 : Int) = (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257 : Int) * 2255450884009 * 17330076870062028000739532011700199723933719847109455388939849047900021049961822809778018878812963612271659148492938947074216734596082387189857808481 := rfl
  have hBridge31 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) = N3.frac (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257) (39087137196525324880931288381542169598428166184086769480366931456413119462186101612014852929275389819867263547125531348273007798175995353735559811457482867480329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2255450884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56427628457 : Int) * (56427628457 : Int) * (5087058690176979571912081 : Int) = (3184077253281236200849 : Int) * 2255450884009 * 2255450884009 := rfl
  have hBridge36 : (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) = N3.frac (3184077253281236200849) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G000082F00LogY ^ 2) = (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogY) := pow_two q11EdgeS002G000082F00LogY
  have hBridge38 : (q11EdgeS002G000082F00LogY ^ 2) = N3.frac (3184077253281236200849) (5087058690176979571912081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5087058690176979571912081 - (3184077253281236200849 : Int) * 1) * (5087058690176979571912081 : Int) = (5083874612923698335711232 : Int) * 1 * 5087058690176979571912081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2)) = N3.frac (5083874612923698335711232) (5087058690176979571912081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39087137196525324880931288381542169598428166184086769480366931456413119462186101612014852929275389819867263547125531348273007798175995353735559811457482867480329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5087058690176979571912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39062671887193694320249313224954327712915122822924943310251151370121743127135394659332103769315938865546139434636295976382936662158392612249176390429705961996288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5083874612923698335711232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257 : Int) * 5087058690176979571912081 * (39062671887193694320249313224954327712915122822924943310251151370121743127135394659332103769315938865546139434636295976382936662158392612249176390429705961996288 : Int) = (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257 : Int) * 39087137196525324880931288381542169598428166184086769480366931456413119462186101612014852929275389819867263547125531348273007798175995353735559811457482867480329 * (5083874612923698335711232 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))) = N3.frac (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257) (39062671887193694320249313224954327712915122822924943310251151370121743127135394659332103769315938865546139434636295976382936662158392612249176390429705961996288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39062671887193694320249313224954327712915122822924943310251151370121743127135394659332103769315938865546139434636295976382936662158392612249176390429705961996288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257 : Int) * (19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144 : Int) = (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257 : Int) * 1 * 39062671887193694320249313224954327712915122822924943310251151370121743127135394659332103769315938865546139434636295976382936662158392612249176390429705961996288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2)))) = N3.frac (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257) (19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G000082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G000082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G000082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G000082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((577969628117 : Int) * 1099511627776 - (1155939256233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G000082F00LogUp - q11EdgeS002G000082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1155939256233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1155939256233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1155939256233 : Int) = (1 : Int) * 1099511627776 * (1155939256233 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G000082F00LogUp - q11EdgeS002G000082F00LogDown) / q11EdgeS002G000082F00LogDown) = N3.frac (1) (1155939256233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1332445360572168718027061297267025872394761841355432276943558828091519813538029399322919057122256383008889698764567812030832418204561845272 : Int) * 19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144 - (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257 : Int) * 26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185) * (7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440 : Int) = (376332507873378438940973848345937089216982220576985796205652326640453099558031580967071659646872573787011035397249783129948176818353119396463003767319553321425783 : Int) * 26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 * 19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) = N3.frac (376332507873378438940973848345937089216982220576985796205652326640453099558031580967071659646872573787011035397249783129948176818353119396463003767319553321425783) (7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G000082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((376332507873378438940973848345937089216982220576985796205652326640453099558031580967071659646872573787011035397249783129948176818353119396463003767319553321425783 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440) * (717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 : Int) = (1527102181266499468168020015354606727547271567386110807763327944984932230845013374960963947006626734604087265818619794702846890780278267753210344844241896488519152005617103666119 : Int) * 7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) + ((q11EdgeS002G000082F00LogK : Rat) * L2.lo)) = N3.frac (1527102181266499468168020015354606727547271567386110807763327944984932230845013374960963947006626734604087265818619794702846890780278267753210344844241896488519152005617103666119) (717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2506521446094928718882664265267902694912053714471017195741115546249478517324521157307143325197772743872543947055828991817905102488496859285988818385906132561428480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1332445360572168718027061297267025872394761841355432276943558828091519813538029399322919057122256383008889698764567812030832418204561845272 : Int) * 19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144 + (58802172985266366291127865220533161644096391760999305652843061201426312546756257389679704469066136384492264445249120645274088744442856085257 : Int) * 26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185) * (2506521446094928718882664265267902694912053714471017195741115546249478517324521157307143325197772743872543947055828991817905102488496859285988818385906132561428480 : Int) = (125444169291126146328750507181530730420383558932265443557202182765474188303573579364056640102624963992354802612810236048669073480398314097774684033513517502357891 : Int) * 26623819113289683434553067070748153981877446143667549670916961100153719990391212862238198266758078129854090959827501450026571925263519205185 * 19531335943596847160124656612477163856457561411462471655125575685060871563567697329666051884657969432773069717318147988191468331079196306124588195214852980998144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) = N3.frac (125444169291126146328750507181530730420383558932265443557202182765474188303573579364056640102624963992354802612810236048669073480398314097774684033513517502357891) (2506521446094928718882664265267902694912053714471017195741115546249478517324521157307143325197772743872543947055828991817905102488496859285988818385906132561428480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2506521446094928718882664265267902694912053714471017195741115546249478517324521157307143325197772743872543947055828991817905102488496859285988818385906132561428480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1155939256233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((125444169291126146328750507181530730420383558932265443557202182765474188303573579364056640102624963992354802612810236048669073480398314097774684033513517502357891 : Int) * 1155939256233 + (1 : Int) * 2506521446094928718882664265267902694912053714471017195741115546249478517324521157307143325197772743872543947055828991817905102488496859285988818385906132561428480) * (7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440 : Int) = (376332507879883594250888615052892899069597700560965478852487810850480174027555691076715865537476320736826318139531432024365598739748212607990637482550151860233353 : Int) * 2506521446094928718882664265267902694912053714471017195741115546249478517324521157307143325197772743872543947055828991817905102488496859285988818385906132561428480 * 1155939256233 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) + ((q11EdgeS002G000082F00LogUp - q11EdgeS002G000082F00LogDown) / q11EdgeS002G000082F00LogDown)) = N3.frac (376332507879883594250888615052892899069597700560965478852487810850480174027555691076715865537476320736826318139531432024365598739748212607990637482550151860233353) (7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G000082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((376332507879883594250888615052892899069597700560965478852487810850480174027555691076715865537476320736826318139531432024365598739748212607990637482550151860233353 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440) * (717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 : Int) = (1527102181267119848124501325218823548104156281357381445933669815067812845052395019212395365668366507149480215177470426759013569918928928662661713141592500571807484884251857388601 : Int) * 7519564338284786156647992795803708084736161143413051587223346638748435551973563471921429975593318231617631841167486975453715307465490577857966455157718397684285440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) + ((q11EdgeS002G000082F00LogUp - q11EdgeS002G000082F00LogDown) / q11EdgeS002G000082F00LogDown)) + ((q11EdgeS002G000082F00LogK : Rat) * L2.hi)) = N3.frac (1527102181267119848124501325218823548104156281357381445933669815067812845052395019212395365668366507149480215177470426759013569918928928662661713141592500571807484884251857388601) (717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341397540214 : Int) * 717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 ≤ (1527102181266499468168020015354606727547271567386110807763327944984932230845013374960963947006626734604087265818619794702846890780278267753210344844241896488519152005617103666119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75571919052020657146452712631176769357110429162282418713594380519499189412122950084062423691243553119702132409949835368893898788936341948820232918995916231236747321038910521344 rfl
  have hInt114 : (1527102181266499468168020015354606727547271567386110807763327944984932230845013374960963947006626734604087265818619794702846890780278267753210344844241896488519152005617103666119 : Int) * 1099511627776 < ((2341397540214 : Int)+1) * 717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641549618946635249211121063213750835769858063671146115529354784705380604896879303631589086127149985509603882716038836454008333139458984461279412233832147512763252678961089478655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) + ((q11EdgeS002G000082F00LogK : Rat) * L2.lo))) = N3.frac (2341397540214) 1099511627776 := root129_rdn_cert (2341397540214 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341397540216 : Int)-1) * 717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 < (1527102181267119848124501325218823548104156281357381445933669815067812845052395019212395365668366507149480215177470426759013569918928928662661713141592500571807484884251857388601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40565356843733800914560842685859826354090610035761825706625373527483100857832847166851757377846613593790121806232402056081439629627515269164871559435014624274665292098097381375 rfl
  have hInt118 : (1527102181267119848124501325218823548104156281357381445933669815067812845052395019212395365668366507149480215177470426759013569918928928662661713141592500571807484884251857388601 : Int) * 1099511627776 ≤ (2341397540216 : Int) * 717121537998655906357573775844927605126968492833428534242949165224879794309002253715651509818393538629306015125988671822902231928395326410099645152828063744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676556181154922105443012933159067778772877882797666708536323791697396693451169406548799752440546925035515893319756269766820792298767811140934773593393049119725334707901902618624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) + ((q11EdgeS002G000082F00LogUp - q11EdgeS002G000082F00LogDown) / q11EdgeS002G000082F00LogDown)) + ((q11EdgeS002G000082F00LogK : Rat) * L2.hi))) = N3.frac (2341397540216) 1099511627776 := root129_rup_cert (2341397540216 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G000082F00LogPositive.lo = N3.frac (1170698770107) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G000082F00LogPositive.hi = N3.frac (292674692527) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341397540214 : Int) * 549755813888 = (1170698770107 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) + ((q11EdgeS002G000082F00LogK : Rat) * L2.lo))) = q11EdgeS002G000082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341397540216 : Int) * 137438953472 = (292674692527 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F00LogY * q11EdgeS002G000082F00LogP6) / ((1 : Rat) - (q11EdgeS002G000082F00LogY ^ 2))))) + ((q11EdgeS002G000082F00LogUp - q11EdgeS002G000082F00LogDown) / q11EdgeS002G000082F00LogDown)) + ((q11EdgeS002G000082F00LogK : Rat) * L2.hi))) = q11EdgeS002G000082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G000082F00LogValue : QI := ⟨((1170698770107 : Rat) / 549755813888), ((292674692527 : Rat) / 137438953472)⟩
theorem q11EdgeS002G000082F00LogValue_exact : logI q11EdgeS002G000082F00LogArgument = q11EdgeS002G000082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082F00LogArgument q11EdgeS002G000082F00LogK q11EdgeS002G000082F00LogPositive q11EdgeS002G000082F00LogValue q11EdgeS002G000082F00LogK_exact q11EdgeS002G000082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F00LogArgument = N3.frac (51727149152065313084715558739037940080761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (51727149152065313084715558739037940080761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51727149152065313084715558739037940080760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F00LogPositive.lo = N3.frac (1170698770107) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G000082F00LogPositive.hi = N3.frac (292674692527) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G000082F00LogValue.lo = N3.frac (1170698770107) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G000082F00LogValue.hi = N3.frac (292674692527) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1170698770107 : Int) * 549755813888 = (1170698770107 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G000082F00LogPositive.lo = q11EdgeS002G000082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292674692527 : Int) * 137438953472 = (292674692527 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G000082F00LogPositive.hi = q11EdgeS002G000082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082F00AtanMagnitude : Rat := ((227166944640247304181 : Rat) / 11060217668750000000)
def q11EdgeS002G000082F00AtanReduced : Rat := ((11060217668750000000 : Rat) / 227166944640247304181)
def q11EdgeS002G000082F00AtanRatio : Rat := ((11060217668750000000 : Rat) / 227166944640247304181)
def q11EdgeS002G000082F00AtanDown : Rat := ((53532603309 : Rat) / 1099511627776)
def q11EdgeS002G000082F00AtanUp : Rat := ((26766301655 : Rat) / 549755813888)
def q11EdgeS002G000082F00AtanIndex : Nat := 0
theorem q11EdgeS002G000082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082F00AtanArgument = q11EdgeS002G000082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082F00AtanArgument = N3.frac (227166944640247304181) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (227166944640247304181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227166944640247304181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082F00AtanMagnitude = N3.frac (227166944640247304181) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227166944640247304181 : Int) * 11060217668750000000 = (227166944640247304181 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082F00AtanArgument = q11EdgeS002G000082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082F00AtanMagnitude = q11EdgeS002G000082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G000082F00AtanMagnitude = N3.frac (227166944640247304181) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (227166944640247304181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216106726971497304180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (227166944640247304181 : Int) = (11060217668750000000 : Int) * 1 * (227166944640247304181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082F00AtanMagnitude) = N3.frac (11060217668750000000) (227166944640247304181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082F00AtanReduced = N3.frac (11060217668750000000) (227166944640247304181) := rfl
  have hInt14 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 227166944640247304181 = (11060217668750000000 : Int) * 227166944640247304181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082F00AtanMagnitude) = q11EdgeS002G000082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082F00AtanIndex_exact : atIdx q11EdgeS002G000082F00AtanReduced = q11EdgeS002G000082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G000082F00AtanReduced = N3.frac (11060217668750000000) (227166944640247304181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (227166944640247304181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227166944640247304180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 227166944640247304181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138685203290247304180 rfl
  have hBridge13 : q11EdgeS002G000082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082F00AtanIndex]
theorem q11EdgeS002G000082F00AtanRatio_exact : (q11EdgeS002G000082F00AtanReduced - (q11EdgeS002G000082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082F00AtanReduced * ((q11EdgeS002G000082F00AtanIndex : Rat) / 4)) = q11EdgeS002G000082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G000082F00AtanReduced = N3.frac (11060217668750000000) (227166944640247304181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 227166944640247304181) * (227166944640247304181 : Int) = (11060217668750000000 : Int) * 227166944640247304181 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082F00AtanReduced - ((q11EdgeS002G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (227166944640247304181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227166944640247304181 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082F00AtanReduced * ((q11EdgeS002G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082F00AtanReduced * ((q11EdgeS002G000082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (227166944640247304181 : Int) = (11060217668750000000 : Int) * 227166944640247304181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F00AtanReduced - ((q11EdgeS002G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F00AtanReduced * ((q11EdgeS002G000082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (227166944640247304181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082F00AtanRatio = N3.frac (11060217668750000000) (227166944640247304181) := rfl
  have hInt35 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (227166944640247304181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 227166944640247304181 = (11060217668750000000 : Int) * 227166944640247304181 := rfl
  have hBridge38 : ((q11EdgeS002G000082F00AtanReduced - ((q11EdgeS002G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F00AtanReduced * ((q11EdgeS002G000082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082F00AtanDown_exact : rdn q11EdgeS002G000082F00AtanRatio = q11EdgeS002G000082F00AtanDown := by
  have hBridge1 : q11EdgeS002G000082F00AtanRatio = N3.frac (11060217668750000000) (227166944640247304181) := rfl
  have hInt2 : 0 < (227166944640247304181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53532603309 : Int) * 227166944640247304181 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180265816821869865071 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((53532603309 : Int)+1) * 227166944640247304181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46901127818377439109 rfl
  have hBridge5 : (rdn q11EdgeS002G000082F00AtanRatio) = N3.frac (53532603309) 1099511627776 := root129_rdn_cert (53532603309 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53532603309 : Int) * 1099511627776 = (53532603309 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082F00AtanRatio) = q11EdgeS002G000082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082F00AtanUp_exact : rup q11EdgeS002G000082F00AtanRatio = q11EdgeS002G000082F00AtanUp := by
  have hBridge1 : q11EdgeS002G000082F00AtanRatio = N3.frac (11060217668750000000) (227166944640247304181) := rfl
  have hInt2 : 0 < (227166944640247304181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53532603310 : Int)-1) * 227166944640247304181 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180265816821869865070 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (53532603310 : Int) * 227166944640247304181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46901127818377439110 rfl
  have hBridge5 : (rup q11EdgeS002G000082F00AtanRatio) = N3.frac (53532603310) 1099511627776 := root129_rup_cert (53532603310 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F00AtanUp = N3.frac (26766301655) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53532603310 : Int) * 549755813888 = (26766301655 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082F00AtanRatio) = q11EdgeS002G000082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082F00AtanH0 : Rat := ((993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G000082F00AtanH1 : Rat := ((821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G000082F00AtanH2 : Rat := ((135817292300249701676449152730406744875394673654331220713377669792839644277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G000082F00AtanH3 : Rat := ((16046935061286971489673805049382545472834310015095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G000082F00AtanH4 : Rat := ((13272392359207572102022607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G000082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F00AtanP1 : Rat := ((2865739617038757749481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G000082F00AtanP2 : Rat := ((8212463552665445925308427940698831955769361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G000082F00AtanP3 : Rat := ((23534782156360230940123635496628625689057395585485763166253451641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G000082F00AtanP4 : Rat := ((67444557603858357519287575922324739549140993210717269236144446359097110129053426348321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G000082F00AtanP5 : Rat := ((193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G000082F00AtanP6 : Rat := ((553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G000082F00AtanH6_exact : hsum (-q11EdgeS002G000082F00AtanDown ^ 2) 6 0 = q11EdgeS002G000082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge8 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (-2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082F00AtanH5_exact : hsum (-q11EdgeS002G000082F00AtanDown ^ 2) 5 1 = q11EdgeS002G000082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge8 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (-2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2865739617038757749481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH6)) = q11EdgeS002G000082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F00AtanDown ^ 2) 5 0 q11EdgeS002G000082F00AtanH6 q11EdgeS002G000082F00AtanH5 q11EdgeS002G000082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6fdaacbebb847a9 : q11EdgeS002G000082F00AtanH4 = N3.frac (13272392359207572102022607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanH4_exact : hsum (-q11EdgeS002G000082F00AtanDown ^ 2) 4 2 = q11EdgeS002G000082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge8 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (-2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F00AtanH4 = N3.frac (13272392359207572102022607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6fdaacbebb847a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2865739617038757749481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2865739617038757749481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH5) = N3.frac (-2865739617038757749481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2865739617038757749481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272392359207572102022607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH5)) = N3.frac (13272392359207572102022607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272392359207572102022607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272392359207572102022607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH5)) = q11EdgeS002G000082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F00AtanDown ^ 2) 4 1 q11EdgeS002G000082F00AtanH5 q11EdgeS002G000082F00AtanH4 q11EdgeS002G000082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bce20e159f9de887 : q11EdgeS002G000082F00AtanH3 = N3.frac (16046935061286971489673805049382545472834310015095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanH3_exact : hsum (-q11EdgeS002G000082F00AtanDown ^ 2) 3 3 = q11EdgeS002G000082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge8 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (-2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F00AtanH3 = N3.frac (16046935061286971489673805049382545472834310015095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bce20e159f9de887
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F00AtanH4 = N3.frac (13272392359207572102022607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6fdaacbebb847a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2865739617038757749481 : Int) * (13272392359207572102022607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4226135621851515795246872928081106197278279663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH4) = N3.frac (-4226135621851515795246872928081106197278279663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4226135621851515795246872928081106197278279663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16046935061286971489673805049382545472834310015095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH4)) = N3.frac (16046935061286971489673805049382545472834310015095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16046935061286971489673805049382545472834310015095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16046935061286971489673805049382545472834310015095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH4)) = q11EdgeS002G000082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F00AtanDown ^ 2) 3 2 q11EdgeS002G000082F00AtanH4 q11EdgeS002G000082F00AtanH3 q11EdgeS002G000082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e69884d480a56b1b : q11EdgeS002G000082F00AtanH2 = N3.frac (135817292300249701676449152730406744875394673654331220713377669792839644277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanH2_exact : hsum (-q11EdgeS002G000082F00AtanDown ^ 2) 2 4 = q11EdgeS002G000082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge8 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (-2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F00AtanH2 = N3.frac (135817292300249701676449152730406744875394673654331220713377669792839644277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e69884d480a56b1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F00AtanH3 = N3.frac (16046935061286971489673805049382545472834310015095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bce20e159f9de887
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2865739617038757749481 : Int) * (16046935061286971489673805049382545472834310015095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-45986337537178340292950965359596168664317281018287812397201541338415695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH3) = N3.frac (-45986337537178340292950965359596168664317281018287812397201541338415695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-45986337537178340292950965359596168664317281018287812397201541338415695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135817292300249701676449152730406744875394673654331220713377669792839644277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH3)) = N3.frac (135817292300249701676449152730406744875394673654331220713377669792839644277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135817292300249701676449152730406744875394673654331220713377669792839644277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135817292300249701676449152730406744875394673654331220713377669792839644277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH3)) = q11EdgeS002G000082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F00AtanDown ^ 2) 2 3 q11EdgeS002G000082F00AtanH3 q11EdgeS002G000082F00AtanH2 q11EdgeS002G000082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_082d815e3bbf401b : q11EdgeS002G000082F00AtanH1 = N3.frac (821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanH1_exact : hsum (-q11EdgeS002G000082F00AtanDown ^ 2) 1 5 = q11EdgeS002G000082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge8 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (-2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F00AtanH1 = N3.frac (821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_082d815e3bbf401b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F00AtanH2 = N3.frac (135817292300249701676449152730406744875394673654331220713377669792839644277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e69884d480a56b1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2865739617038757749481 : Int) * (135817292300249701676449152730406744875394673654331220713377669792839644277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-389216995223758601676792481036931131292590056551116370160793710451490761363956642009493121370237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH2) = N3.frac (-389216995223758601676792481036931131292590056551116370160793710451490761363956642009493121370237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-389216995223758601676792481036931131292590056551116370160793710451490761363956642009493121370237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH2)) = N3.frac (821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH2)) = q11EdgeS002G000082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F00AtanDown ^ 2) 1 4 q11EdgeS002G000082F00AtanH2 q11EdgeS002G000082F00AtanH1 q11EdgeS002G000082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06795fae87fc50b4 : q11EdgeS002G000082F00AtanH0 = N3.frac (993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanH0_exact : hsum (-q11EdgeS002G000082F00AtanDown ^ 2) 0 6 = q11EdgeS002G000082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge8 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (-2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F00AtanH0 = N3.frac (993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06795fae87fc50b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F00AtanH1 = N3.frac (821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_082d815e3bbf401b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2865739617038757749481 : Int) * (821187357843879105917052979432166770728163470937657967319128637880200122141454741832811924106471049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-784436381461529142892438401914343294389763520550389832633311797052918287611726431635633475183589022174385474229373758523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH1) = N3.frac (-784436381461529142892438401914343294389763520550389832633311797052918287611726431635633475183589022174385474229373758523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-784436381461529142892438401914343294389763520550389832633311797052918287611726431635633475183589022174385474229373758523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH1)) = N3.frac (993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F00AtanDown ^ 2)) * q11EdgeS002G000082F00AtanH1)) = q11EdgeS002G000082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F00AtanDown ^ 2) 0 5 q11EdgeS002G000082F00AtanH1 q11EdgeS002G000082F00AtanH0 q11EdgeS002G000082F00AtanH1_exact hBridge33
theorem q11EdgeS002G000082F00AtanP0_exact : (q11EdgeS002G000082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e37c465ac1d4387 : q11EdgeS002G000082F00AtanP1 = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanP1_exact : (q11EdgeS002G000082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G000082F00AtanP1 = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e37c465ac1d4387
  have hBridge2 : q11EdgeS002G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge10 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2865739617038757749481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F00AtanP0 * (q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2865739617038757749481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2865739617038757749481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F00AtanP0 * (q11EdgeS002G000082F00AtanDown ^ 2)) = q11EdgeS002G000082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00AtanDown ^ 2) 0 q11EdgeS002G000082F00AtanP0 q11EdgeS002G000082F00AtanP1 q11EdgeS002G000082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ca942c3222f418e : q11EdgeS002G000082F00AtanP2 = N3.frac (8212463552665445925308427940698831955769361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanP2_exact : (q11EdgeS002G000082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G000082F00AtanP2 = N3.frac (8212463552665445925308427940698831955769361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ca942c3222f418e
  have hBridge2 : q11EdgeS002G000082F00AtanP1 = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e37c465ac1d4387
  have hBridge3 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge10 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2865739617038757749481 : Int) * (2865739617038757749481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8212463552665445925308427940698831955769361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F00AtanP1 * (q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (8212463552665445925308427940698831955769361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8212463552665445925308427940698831955769361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8212463552665445925308427940698831955769361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F00AtanP1 * (q11EdgeS002G000082F00AtanDown ^ 2)) = q11EdgeS002G000082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00AtanDown ^ 2) 1 q11EdgeS002G000082F00AtanP1 q11EdgeS002G000082F00AtanP2 q11EdgeS002G000082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_827d1eed3a25bcbb : q11EdgeS002G000082F00AtanP3 = N3.frac (23534782156360230940123635496628625689057395585485763166253451641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanP3_exact : (q11EdgeS002G000082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G000082F00AtanP3 = N3.frac (23534782156360230940123635496628625689057395585485763166253451641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_827d1eed3a25bcbb
  have hBridge2 : q11EdgeS002G000082F00AtanP2 = N3.frac (8212463552665445925308427940698831955769361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ca942c3222f418e
  have hBridge3 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge10 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8212463552665445925308427940698831955769361 : Int) * (2865739617038757749481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23534782156360230940123635496628625689057395585485763166253451641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F00AtanP2 * (q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (23534782156360230940123635496628625689057395585485763166253451641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23534782156360230940123635496628625689057395585485763166253451641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23534782156360230940123635496628625689057395585485763166253451641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F00AtanP2 * (q11EdgeS002G000082F00AtanDown ^ 2)) = q11EdgeS002G000082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00AtanDown ^ 2) 2 q11EdgeS002G000082F00AtanP2 q11EdgeS002G000082F00AtanP3 q11EdgeS002G000082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_93b88b3caec32109 : q11EdgeS002G000082F00AtanP4 = N3.frac (67444557603858357519287575922324739549140993210717269236144446359097110129053426348321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanP4_exact : (q11EdgeS002G000082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G000082F00AtanP4 = N3.frac (67444557603858357519287575922324739549140993210717269236144446359097110129053426348321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93b88b3caec32109
  have hBridge2 : q11EdgeS002G000082F00AtanP3 = N3.frac (23534782156360230940123635496628625689057395585485763166253451641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_827d1eed3a25bcbb
  have hBridge3 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge10 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23534782156360230940123635496628625689057395585485763166253451641 : Int) * (2865739617038757749481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (67444557603858357519287575922324739549140993210717269236144446359097110129053426348321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F00AtanP3 * (q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (67444557603858357519287575922324739549140993210717269236144446359097110129053426348321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67444557603858357519287575922324739549140993210717269236144446359097110129053426348321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (67444557603858357519287575922324739549140993210717269236144446359097110129053426348321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F00AtanP3 * (q11EdgeS002G000082F00AtanDown ^ 2)) = q11EdgeS002G000082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00AtanDown ^ 2) 3 q11EdgeS002G000082F00AtanP3 q11EdgeS002G000082F00AtanP4 q11EdgeS002G000082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f0faf7c6a76152e0 : q11EdgeS002G000082F00AtanP5 = N3.frac (193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanP5_exact : (q11EdgeS002G000082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G000082F00AtanP5 = N3.frac (193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0faf7c6a76152e0
  have hBridge2 : q11EdgeS002G000082F00AtanP4 = N3.frac (67444557603858357519287575922324739549140993210717269236144446359097110129053426348321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93b88b3caec32109
  have hBridge3 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge10 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67444557603858357519287575922324739549140993210717269236144446359097110129053426348321 : Int) * (2865739617038757749481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F00AtanP4 * (q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F00AtanP4 * (q11EdgeS002G000082F00AtanDown ^ 2)) = q11EdgeS002G000082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00AtanDown ^ 2) 4 q11EdgeS002G000082F00AtanP4 q11EdgeS002G000082F00AtanP5 q11EdgeS002G000082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d148d8c6c4e75d61 : q11EdgeS002G000082F00AtanP6 = N3.frac (553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanP6_exact : (q11EdgeS002G000082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G000082F00AtanP6 = N3.frac (553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d148d8c6c4e75d61
  have hBridge2 : q11EdgeS002G000082F00AtanP5 = N3.frac (193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0faf7c6a76152e0
  have hBridge3 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53532603309 : Int) * (53532603309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2865739617038757749481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F00AtanDown ^ 2) = (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanDown) := pow_two q11EdgeS002G000082F00AtanDown
  have hBridge10 : (q11EdgeS002G000082F00AtanDown ^ 2) = N3.frac (2865739617038757749481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193278540679029486467039463796242001358373292333254686939682970031170911529355714955708051411129909962971401 : Int) * (2865739617038757749481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F00AtanP5 * (q11EdgeS002G000082F00AtanDown ^ 2)) = N3.frac (553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F00AtanP5 * (q11EdgeS002G000082F00AtanDown ^ 2)) = q11EdgeS002G000082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F00AtanDown ^ 2) 5 q11EdgeS002G000082F00AtanP5 q11EdgeS002G000082F00AtanP6 q11EdgeS002G000082F00AtanP5_exact hBridge19
def q11EdgeS002G000082F00AtanSeries : QI := ⟨((835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Rat) / (5005 * 2 ^ 520)), ((835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G000082F00AtanShifted : QI := ⟨((835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Rat) / (5005 * 2 ^ 520)), ((835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G000082F00AtanPositive : QI := ⟨((498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G000082F00AtanValue : QI := ⟨((836809231103 : Rat) / 549755813888), ((3268786059 : Rat) / 2147483648)⟩
private theorem root158SharedFracBridge_f2de95b152808803 : q11EdgeS002G000082F00AtanSeries.lo = N3.frac (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e059eae8971d2661 : q11EdgeS002G000082F00AtanSeries.hi = N3.frac (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanSeries_exact : atser q11EdgeS002G000082F00AtanRatio = q11EdgeS002G000082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082F00AtanRatio q11EdgeS002G000082F00AtanDown q11EdgeS002G000082F00AtanUp q11EdgeS002G000082F00AtanH0 q11EdgeS002G000082F00AtanP6 q11EdgeS002G000082F00AtanSeries
    q11EdgeS002G000082F00AtanDown_exact q11EdgeS002G000082F00AtanUp_exact q11EdgeS002G000082F00AtanH0_exact q11EdgeS002G000082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F00AtanDown = N3.frac (53532603309) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082F00AtanUp = N3.frac (26766301655) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082F00AtanH0 = N3.frac (993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06795fae87fc50b4
  have hBridge7 : q11EdgeS002G000082F00AtanP6 = N3.frac (553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d148d8c6c4e75d61
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53532603309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53532603309 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (53532603309 : Int) * (993381766681998277874636442819245228322546966718700662607170540471096416188872133500777827537669476080648335735278411191237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (53178312050181006960884064326037516398582038269873427963265110241950334428130457542821628884516876317383211448447708022972276458003233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanH0) = N3.frac (53178312050181006960884064326037516398582038269873427963265110241950334428130457542821628884516876317383211448447708022972276458003233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53532603309 : Int) * (553885971147331921739451448570029514313613475232028216679915439760327521177706883784081146592336715382097388469184348546325592881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29650957971850339360230687651564805296172607587953063255020610264353899227121479103891780829593438523905857857325716501522038773252807443229 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanP6) = N3.frac (29650957971850339360230687651564805296172607587953063255020610264353899227121479103891780829593438523905857857325716501522038773252807443229) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29650957971850339360230687651564805296172607587953063255020610264353899227121479103891780829593438523905857857325716501522038773252807443229 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29650957971850339360230687651564805296172607587953063255020610264353899227121479103891780829593438523905857857325716501522038773252807443229 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanP6) / (13 : Rat)) = N3.frac (29650957971850339360230687651564805296172607587953063255020610264353899227121479103891780829593438523905857857325716501522038773252807443229) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((53178312050181006960884064326037516398582038269873427963265110241950334428130457542821628884516876317383211448447708022972276458003233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29650957971850339360230687651564805296172607587953063255020610264353899227121479103891780829593438523905857857325716501522038773252807443229 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanH0) - ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanP6) / (13 : Rat))) = N3.frac (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((53178312050181006960884064326037516398582038269873427963265110241950334428130457542821628884516876317383211448447708022972276458003233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29650957971850339360230687651564805296172607587953063255020610264353899227121479103891780829593438523905857857325716501522038773252807443229 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (835752248252838616234941113884292883663376534841184466808553926857197177772407079040122313989219287468422080105774445484540612975349776901696038847974495514269 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanH0) + ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanP6) / (13 : Rat))) = N3.frac (835752248252838616234941113884292883663376534841184466808553926857197177772407079040122313989219287468422080105774445484540612975349776901696038847974495514269) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26766301655 : Int) * 1099511627776 - (53532603309 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G000082F00AtanUp - q11EdgeS002G000082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((835752248252838616234941113884292883663376534841184466808553926857197177772407079040122313989219287468422080105774445484540612975349776901696038847974495514269 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanH0) + ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F00AtanUp - q11EdgeS002G000082F00AtanDown)) = N3.frac (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082F00AtanSeries.lo = N3.frac (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2de95b152808803
  have hBridge52 : q11EdgeS002G000082F00AtanSeries.hi = N3.frac (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e059eae8971d2661
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanH0) - ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanP6) / (13 : Rat))) = q11EdgeS002G000082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanH0) + ((q11EdgeS002G000082F00AtanDown * q11EdgeS002G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F00AtanUp - q11EdgeS002G000082F00AtanDown)) = q11EdgeS002G000082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_62ee10f0aa4635ae : q11EdgeS002G000082F00AtanShifted.lo = N3.frac (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08fd8f82a276c493 : q11EdgeS002G000082F00AtanShifted.hi = N3.frac (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanShifted_exact : atanS q11EdgeS002G000082F00AtanReduced = q11EdgeS002G000082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082F00AtanReduced q11EdgeS002G000082F00AtanRatio q11EdgeS002G000082F00AtanIndex q11EdgeS002G000082F00AtanSeries q11EdgeS002G000082F00AtanShifted
    q11EdgeS002G000082F00AtanIndex_exact q11EdgeS002G000082F00AtanRatio_exact q11EdgeS002G000082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F00AtanSeries.lo = N3.frac (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2de95b152808803
  have hBridge5 : q11EdgeS002G000082F00AtanSeries.hi = N3.frac (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e059eae8971d2661
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082F00AtanSeries.lo) = N3.frac (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082F00AtanSeries.hi) = N3.frac (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082F00AtanShifted.lo = N3.frac (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62ee10f0aa4635ae
  have hBridge17 : q11EdgeS002G000082F00AtanShifted.hi = N3.frac (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08fd8f82a276c493
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082F00AtanSeries.lo) = q11EdgeS002G000082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082F00AtanSeries.hi) = q11EdgeS002G000082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d472f87b817e82ec : q11EdgeS002G000082F00AtanPositive.lo = N3.frac (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd97735e191d4234 : q11EdgeS002G000082F00AtanPositive.hi = N3.frac (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F00AtanPositive_exact : atanP q11EdgeS002G000082F00AtanMagnitude = q11EdgeS002G000082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082F00AtanMagnitude q11EdgeS002G000082F00AtanReduced q11EdgeS002G000082F00AtanShifted q11EdgeS002G000082F00AtanPositive
    q11EdgeS002G000082F00AtanReduced_exact q11EdgeS002G000082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F00AtanMagnitude = N3.frac (227166944640247304181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (227166944640247304181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216106726971497304180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082F00AtanShifted.lo = N3.frac (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62ee10f0aa4635ae
  have hBridge24 : q11EdgeS002G000082F00AtanShifted.hi = N3.frac (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08fd8f82a276c493
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (835752248268462967729272655002357777798491332201456200512592107467247258355332064592915240917921419514254857421429379274803253122941494019970876715932477845149 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F00AtanShifted.hi) = N3.frac (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (835752248252838593403703475559531576285747043136284388755646084133338471406537175487619909105680377471750841318826782077030062834548070729726183443312764227939 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F00AtanShifted.lo) = N3.frac (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082F00AtanPositive.lo = N3.frac (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d472f87b817e82ec
  have hBridge46 : q11EdgeS002G000082F00AtanPositive.hi = N3.frac (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd97735e191d4234
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F00AtanShifted.hi) = q11EdgeS002G000082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F00AtanShifted.lo) = q11EdgeS002G000082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082F00AtanValue_exact : atanI q11EdgeS002G000082F00AtanArgument = q11EdgeS002G000082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082F00AtanArgument q11EdgeS002G000082F00AtanMagnitude q11EdgeS002G000082F00AtanPositive q11EdgeS002G000082F00AtanValue
    q11EdgeS002G000082F00AtanMagnitude_exact q11EdgeS002G000082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F00AtanArgument = N3.frac (227166944640247304181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (227166944640247304181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227166944640247304181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F00AtanPositive.lo = N3.frac (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d472f87b817e82ec
  have hBridge10 : q11EdgeS002G000082F00AtanPositive.hi = N3.frac (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd97735e191d4234
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1673618462206 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54120109815523020879710727697831420113892141153533571492245457158250294399098635787648506559397526864420716968015053243704282963836467441987539532518946808901416527748661248 rfl
  have hInt13 : (498756468218073894879807157779915408078397003668047019998813339747376837678412943139650511707501470818194585753933342085456373045587681601961463414550546298759560970583062423 : Int) * 1099511627776 < ((1673618462206 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 273546290034880780308609560954611255022993727655377213935032008788172698621009287156166829682425479266383040113153709864318364416406660402650646079177590791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G000082F00AtanPositive.lo) = N3.frac (1673618462206) 1099511627776 := root129_rdn_cert (1673618462206 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1673618462208 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54120590422644861095304812271275476470505362333078179500590214777760825422253637151746171608532235225667278274719038350191846390758319186579048033893277887319828135344603135 rfl
  have hInt17 : (498756468218371906171529740790879047444002459501742960863148015202984288085132973221177352697463175327828366111415852600992235212653861402499224762272908209062959723348576361 : Int) * 1099511627776 ≤ (1673618462208 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273545809427758940093015476381167198666380506475832605926687251168662167597854285792069164633290770905136478806449724757830800989484808658059137577803259712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G000082F00AtanPositive.hi) = N3.frac (1673618462208) 1099511627776 := root129_rup_cert (1673618462208 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082F00AtanValue.lo = N3.frac (836809231103) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G000082F00AtanValue.hi = N3.frac (3268786059) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673618462206 : Int) * 549755813888 = (836809231103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082F00AtanPositive.lo) = q11EdgeS002G000082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673618462208 : Int) * 2147483648 = (3268786059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082F00AtanPositive.hi) = q11EdgeS002G000082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082F00 : EV := ⟨⟨((221119390321 : Rat) / 549755813888), ((221119390323 : Rat) / 549755813888)⟩, ⟨((1170698770107 : Rat) / 1099511627776), ((292674692527 : Rat) / 274877906944)⟩, ⟨((836809231103 : Rat) / 549755813888), ((3268786059 : Rat) / 2147483648)⟩⟩
theorem q11EdgeS002G000082F00AtU_exact : edge q11EdgeS002G000082F00U q11EdgeS002G000082Y = q11EdgeS002G000082F00 := by
  refine q11Edge082_exact q11EdgeS002G000082F00U q11EdgeS002G000082Y q11EdgeS002G000082F00LogArgument q11EdgeS002G000082F00AtanArgument q11EdgeS002G000082F00LogValue q11EdgeS002G000082F00AtanValue q11EdgeS002G000082F00
    q11EdgeS002G000082F00LogArgument_exact q11EdgeS002G000082F00AtanArgument_exact q11EdgeS002G000082F00LogValue_exact q11EdgeS002G000082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F00U = N3.frac (227166944640247304181) (78423583877207845000) := rfl
  have hBridge5 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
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
  have hInt17 : 0 < (78423583877207845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78423583877207844999 rfl
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (227166944640247304181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227166944640247304181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082F00LogValue.lo = N3.frac (1170698770107) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G000082F00LogValue.hi = N3.frac (292674692527) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1170698770107 : Int) * (1099511627776 : Int) = (1170698770107 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.lo) = N3.frac (1170698770107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (292674692527 : Int) * (274877906944 : Int) = (292674692527 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.hi) = N3.frac (292674692527) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082F00AtanValue.lo = N3.frac (836809231103) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G000082F00AtanValue.hi = N3.frac (3268786059) (2147483648) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1170698770107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71187142331 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.lo) - (1 : Rat)) = N3.frac (71187142331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227166944640247304181 : Int) * (71187142331 : Int) * (86227642364856466961827102720000 : Int) = (16171365621003682433771898385911 : Int) * 78423583877207845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.lo) - (1 : Rat))) = N3.frac (16171365621003682433771898385911) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (836809231103 : Int) * (538922764780352918511419392 : Int) = (115691153040231283139140625 : Int) * 15684716775441569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082F00AtanValue.lo) = N3.frac (115691153040231283139140625) (538922764780352918511419392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((16171365621003682433771898385911 : Int) * 538922764780352918511419392 + (115691153040231283139140625 : Int) * 86227642364856466961827102720000) * (86227642364856466961827102720000 : Int) = (34681950107440687736034398385911 : Int) * 86227642364856466961827102720000 * 538922764780352918511419392 := rfl
  have hBridge57 : ((q11EdgeS002G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F00AtanValue.lo)) = N3.frac (34681950107440687736034398385911) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((292674692527 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (17796785583 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.hi) - (1 : Rat)) = N3.frac (17796785583) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21556910591214116740456775680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227166944640247304181 : Int) * (17796785583 : Int) * (21556910591214116740456775680000 : Int) = (4042841405307712344603036422523 : Int) * 78423583877207845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.hi) - (1 : Rat))) = N3.frac (4042841405307712344603036422523) (21556910591214116740456775680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2105167049923253587935232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (3268786059 : Int) * (2105167049923253587935232 : Int) = (451918566563943499453125 : Int) * 15684716775441569 * 2147483648 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082F00AtanValue.hi) = N3.frac (451918566563943499453125) (2105167049923253587935232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21556910591214116740456775680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2105167049923253587935232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21556910591214116740456775680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4042841405307712344603036422523 : Int) * 2105167049923253587935232 + (451918566563943499453125 : Int) * 21556910591214116740456775680000) * (21556910591214116740456775680000 : Int) = (8670487526922493779003036422523 : Int) * 21556910591214116740456775680000 * 2105167049923253587935232 := rfl
  have hBridge77 : ((q11EdgeS002G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F00AtanValue.hi)) = N3.frac (8670487526922493779003036422523) (21556910591214116740456775680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86227642364856466961827102720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (442238780642 : Int) * 86227642364856466961827102720000 ≤ (34681950107440687736034398385911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9543439473525313101389088423936 rfl
  have hInt80 : (34681950107440687736034398385911 : Int) * 1099511627776 < ((442238780642 : Int)+1) * 86227642364856466961827102720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76684202891331153860438014296063 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F00AtanValue.lo))) = N3.frac (442238780642) 1099511627776 := root129_rdn_cert (442238780642 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21556910591214116740456775680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((442238780646 : Int)-1) * 21556910591214116740456775680000 < (8670487526922493779003036422523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6238721330575770323388725198847 rfl
  have hInt84 : (8670487526922493779003036422523 : Int) * 1099511627776 ≤ (442238780646 : Int) * 21556910591214116740456775680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15318189260638346417068050481152 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F00AtanValue.hi))) = N3.frac (442238780646) 1099511627776 := root129_rup_cert (442238780646 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082F00.g.lo = N3.frac (221119390321) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (442238780642 : Int) * 549755813888 = (221119390321 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F00AtanValue.lo))) = q11EdgeS002G000082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082F00.g.hi = N3.frac (221119390323) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (442238780646 : Int) * 549755813888 = (221119390323 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F00AtanValue.hi))) = q11EdgeS002G000082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082F00.l.lo = N3.frac (1170698770107) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1170698770107 : Int) * 1099511627776 = (1170698770107 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.lo) = q11EdgeS002G000082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082F00.l.hi = N3.frac (292674692527) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (292674692527 : Int) * 274877906944 = (292674692527 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F00LogValue.hi) = q11EdgeS002G000082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082F00.a.lo = N3.frac (836809231103) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836809231103 : Int) * 549755813888 = (836809231103 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G000082F00AtanValue.lo = q11EdgeS002G000082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082F00.a.hi = N3.frac (3268786059) (2147483648) := rfl
  have hInt112 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (3268786059 : Int) * 2147483648 = (3268786059 : Int) * 2147483648 := rfl
  have hBridge115 : q11EdgeS002G000082F00AtanValue.hi = q11EdgeS002G000082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082F00_exact : edge (q11EdgeS002G000082X + frequencyEdge 0) q11EdgeS002G000082Y = q11EdgeS002G000082F00 := by
  rw [q11EdgeS002G000082F00U_exact]
  exact q11EdgeS002G000082F00AtU_exact

end Li2Lean.P0.Q11Data
end
